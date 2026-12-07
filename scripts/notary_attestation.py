"""Level 2 portable auditor attestations with small Lean statement interfaces."""

from __future__ import annotations

import base64
import ctypes
import ctypes.util
import hashlib
import hmac
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from notary_fetch import safe_path, sha256  # noqa: E402
from notary_protocol import canonical, inventory, lean_binary, protected_key  # noqa: E402
from theorem_notary import NotaryError, ROOT, TOOLCHAIN, load  # noqa: E402

ATTESTATION_SCHEMA = 'theorem-notary/auditor-attestation/v1'
ATTESTATION_PROFILE = 'theorem-notary/portable-attestation/v1'
HYBRID_KEY_SCHEMA = 'theorem-notary/hybrid-auditor-key/v1'
HYBRID_SCHEME = 'ed25519+ml-dsa-65'
CLASSICAL_SCHEME = 'ed25519'
HYBRID_KEY_DOMAIN = b'theorem-notary/auditor-key/ed25519+ml-dsa-65\x00'
HYBRID_ED25519_DOMAIN = b'theorem-notary/auditor-attestation/v1/ed25519\x00'
HYBRID_MLDSA65_DOMAIN = b'theorem-notary/auditor-attestation/v1/ml-dsa-65\x00'
CLASSICAL_ED25519_DOMAIN = b'theorem-notary/auditor-attestation/v1\x00'
RECEIPT_SCHEMA = 'theorem-notary/attestation-receipt/v1'
RECEIPT_DOMAIN = b'theorem-notary/attestation-receipt/v1\x00'
ALLOWED_STANDARD_AXIOMS = ('Classical.choice', 'Quot.sound', 'propext')

ED25519_PUBLIC_KEY_BYTES = 32
ED25519_SIGNATURE_BYTES = 64
MLDSA65_PUBLIC_KEY_BYTES = 1952
MLDSA65_PRIVATE_KEY_BYTES = 4032
MLDSA65_SIGNATURE_BYTES = 3309

_MODULE_RE = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*')
_PREMISE_RE = re.compile(r'^NotaryPremise\.([A-Za-z_][A-Za-z_0-9]*)$')
_IDENT_RE = re.compile(r'^[A-Za-z_][A-Za-z_0-9]*$')
_HASH_RE = re.compile(r'^sha256:[0-9a-f]{64}$')
_CACHED_MATHLIB_PATH: str | None = None
_CACHED_MLDSA65: tuple[str | None, _OpenSSLMldsa65] | None = None

_AUDIT_LEAN_SOURCE = r"""
import Lean
import Lean.Util.ForEachExpr

open Lean

private def parseNames (s : String) : List Name :=
  s.splitOn "," |>.filterMap fun part =>
    let trimmed := part.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed.toName

private def exprDeps (e : Expr) : NameSet := runST fun σ => do
  let names : ST.Ref σ NameSet ← ST.mkRef {}
  e.forEach (ω := σ) (m := ST σ) fun node => do
    match node with
    | .const n _ | .proj n _ _ => names.modify fun s => s.insert n
    | _ => pure ()
  return ← names.get

private def declDeps (ci : ConstantInfo) : NameSet := Id.run do
  let mut names := exprDeps ci.type
  if let some value := ci.value? (allowOpaque := true) then
    names := names ++ exprDeps value
  match ci with
  | .inductInfo v => names := names ++ .ofList (v.all ++ v.ctors)
  | .ctorInfo v => names := names.insert v.induct
  | .recInfo v =>
    names := names ++ .ofList v.all
    for rule in v.rules do
      names := (names.insert rule.ctor) ++ exprDeps rule.rhs
  | .quotInfo _ => names := names.insert `Eq
  | _ => pure ()
  return names

private partial def reachableAxioms (env : Environment) (todo : List Name)
    (seen : NameSet := {}) (axioms : Array Name := #[]) : IO (Array Name) := do
  match todo with
  | [] => return axioms
  | name :: rest =>
    if seen.contains name then return ← reachableAxioms env rest seen axioms
    let some ci := env.find? name | throw <| IO.userError s!"Uncovered constant: {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency: {name}"
    let axioms := match ci with | .axiomInfo _ => axioms.push name | _ => axioms
    return ← reachableAxioms env ((declDeps ci).toList ++ rest) (seen.insert name) axioms

def main (args : List String) : IO Unit := do
  if args.length < 4 then
    IO.println "usage: audit.lean <import_mods> <iface_mods> <target_decls> <stub_mods>"
    IO.Process.exit 1
  initSearchPath (← findSysroot)
  let importMods := parseNames (args[0]!)
  let ifaceMods := parseNames (args[1]!)
  let targetDecls := parseNames (args[2]!)
  let stubMods := parseNames (args[3]!)
  let mut imports : Array Import := #[]
  for m in importMods do
    imports := imports.push { module := m }
  let env ← importModules imports {} (trustLevel := 0)
  let mut ifaceIndices : Array ModuleIdx := #[]
  for m in ifaceMods do
    let some idx := env.getModuleIdx? m | throw (IO.userError s!"Interface module not loaded: {m}")
    ifaceIndices := ifaceIndices.push idx
  for m in stubMods do
    if (env.getModuleIdx? m).isNone then
      throw (IO.userError s!"Stub module not loaded: {m}")
  let stubModSet : NameSet := .ofList stubMods
  for i in [:env.header.moduleData.size] do
    let modName := env.header.moduleNames[i]!
    if !(stubModSet.contains modName) then
      for declName in env.header.moduleData[i]!.constNames do
        let declStr := declName.toString
        if declStr == "NotaryPremise" || declStr.startsWith "NotaryPremise." then
          throw (IO.userError s!"Unauthorized NotaryPremise declaration {declName} in non-stub module {modName}")
  let mut ifaceDecls : List Name := []
  for idx in ifaceIndices do
    let data := env.header.moduleData[idx]!
    for declName in data.constNames do
      if !(declName.toString.endsWith "._unsafe_rec") then
        ifaceDecls := declName :: ifaceDecls
  let ifaceAxioms ← reachableAxioms env ifaceDecls
  let ifaceFindings : Array (String × Array String) :=
    #[("__interface_union__", ifaceAxioms.map (·.toString))]
  let mut targetFindings : Array (String × Array String) := #[]
  for declName in targetDecls do
    if !(env.contains declName) then
      throw (IO.userError s!"Missing target declaration: {declName}")
    let axs ← reachableAxioms env [declName]
    targetFindings := targetFindings.push (declName.toString, axs.map (·.toString))
  let jsonObj := Json.mkObj [
    ("iface_axioms", Json.mkObj (ifaceFindings.toList.map fun (n, a) =>
      (n, Json.arr (a.map Json.str)))),
    ("target_axioms", Json.mkObj (targetFindings.toList.map fun (n, a) =>
      (n, Json.arr (a.map Json.str))))
  ]
  IO.println jsonObj.compress
""".lstrip()


class _OpenSSLMldsa65:
    """Thin ctypes wrapper around OpenSSL 3.5+ libcrypto ML-DSA-65 EVP APIs."""

    def __init__(self, lib_path: str) -> None:
        self.lib_path = lib_path
        lib = ctypes.CDLL(lib_path)
        self._lib = lib

        lib.ERR_clear_error.argtypes = []
        lib.ERR_clear_error.restype = None
        lib.EVP_PKEY_CTX_new_from_name.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
        lib.EVP_PKEY_CTX_new_from_name.restype = ctypes.c_void_p
        lib.EVP_PKEY_keygen_init.argtypes = [ctypes.c_void_p]
        lib.EVP_PKEY_keygen_init.restype = ctypes.c_int
        lib.EVP_PKEY_keygen.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
        lib.EVP_PKEY_keygen.restype = ctypes.c_int
        lib.EVP_PKEY_CTX_free.argtypes = [ctypes.c_void_p]
        lib.EVP_PKEY_CTX_free.restype = None
        lib.EVP_PKEY_free.argtypes = [ctypes.c_void_p]
        lib.EVP_PKEY_free.restype = None

        lib.EVP_PKEY_get_raw_public_key.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.POINTER(ctypes.c_size_t),
        ]
        lib.EVP_PKEY_get_raw_public_key.restype = ctypes.c_int
        lib.EVP_PKEY_get_raw_private_key.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.POINTER(ctypes.c_size_t),
        ]
        lib.EVP_PKEY_get_raw_private_key.restype = ctypes.c_int
        lib.EVP_PKEY_new_raw_public_key_ex.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        lib.EVP_PKEY_new_raw_public_key_ex.restype = ctypes.c_void_p
        lib.EVP_PKEY_new_raw_private_key_ex.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        lib.EVP_PKEY_new_raw_private_key_ex.restype = ctypes.c_void_p

        lib.EVP_MD_CTX_new.argtypes = []
        lib.EVP_MD_CTX_new.restype = ctypes.c_void_p
        lib.EVP_MD_CTX_free.argtypes = [ctypes.c_void_p]
        lib.EVP_MD_CTX_free.restype = None
        lib.EVP_DigestSignInit_ex.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
        ]
        lib.EVP_DigestSignInit_ex.restype = ctypes.c_int
        lib.EVP_DigestSign.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.POINTER(ctypes.c_size_t),
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        lib.EVP_DigestSign.restype = ctypes.c_int
        lib.EVP_DigestVerifyInit_ex.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
        ]
        lib.EVP_DigestVerifyInit_ex.restype = ctypes.c_int
        lib.EVP_DigestVerify.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_char_p,
            ctypes.c_size_t,
        ]
        lib.EVP_DigestVerify.restype = ctypes.c_int

        # Probe ML-DSA-65 availability cleanly
        lib.ERR_clear_error()
        ctx = lib.EVP_PKEY_CTX_new_from_name(None, b'ML-DSA-65', None)
        if not ctx:
            lib.ERR_clear_error()
            raise NotaryError(f'OpenSSL library lacks ML-DSA-65 support: {lib_path}')
        lib.EVP_PKEY_CTX_free(ctx)

    def keygen(self) -> tuple[bytes, bytes]:
        """Generate a raw `(private_bytes, public_bytes)` ML-DSA-65 keypair."""
        lib = self._lib
        lib.ERR_clear_error()
        ctx = lib.EVP_PKEY_CTX_new_from_name(None, b'ML-DSA-65', None)
        if not ctx:
            lib.ERR_clear_error()
            raise NotaryError('Failed to allocate OpenSSL ML-DSA-65 keygen context')
        pkey = ctypes.c_void_p()
        try:
            if lib.EVP_PKEY_keygen_init(ctx) != 1 or lib.EVP_PKEY_keygen(ctx, ctypes.byref(pkey)) != 1:
                lib.ERR_clear_error()
                raise NotaryError('OpenSSL ML-DSA-65 key generation failed')
            pub_len = ctypes.c_size_t(0)
            priv_len = ctypes.c_size_t(0)
            if (
                lib.EVP_PKEY_get_raw_public_key(pkey, None, ctypes.byref(pub_len)) != 1
                or lib.EVP_PKEY_get_raw_private_key(pkey, None, ctypes.byref(priv_len)) != 1
                or pub_len.value != MLDSA65_PUBLIC_KEY_BYTES
                or priv_len.value != MLDSA65_PRIVATE_KEY_BYTES
            ):
                lib.ERR_clear_error()
                raise NotaryError('Unexpected ML-DSA-65 raw key length')
            pub_buf = ctypes.create_string_buffer(pub_len.value)
            priv_buf = ctypes.create_string_buffer(priv_len.value)
            if (
                lib.EVP_PKEY_get_raw_public_key(pkey, pub_buf, ctypes.byref(pub_len)) != 1
                or lib.EVP_PKEY_get_raw_private_key(pkey, priv_buf, ctypes.byref(priv_len)) != 1
                or pub_len.value != MLDSA65_PUBLIC_KEY_BYTES
                or priv_len.value != MLDSA65_PRIVATE_KEY_BYTES
            ):
                lib.ERR_clear_error()
                raise NotaryError('Failed to export raw ML-DSA-65 key bytes')
            return priv_buf.raw, pub_buf.raw
        finally:
            if pkey.value:
                lib.EVP_PKEY_free(pkey)
            lib.EVP_PKEY_CTX_free(ctx)

    def sign(self, priv_bytes: bytes, message: bytes) -> bytes:
        """Sign `message` using a raw 4032-byte ML-DSA-65 private key."""
        if len(priv_bytes) != MLDSA65_PRIVATE_KEY_BYTES:
            raise NotaryError('Invalid ML-DSA-65 private key length')
        lib = self._lib
        lib.ERR_clear_error()
        pkey = lib.EVP_PKEY_new_raw_private_key_ex(
            None, b'ML-DSA-65', None, priv_bytes, len(priv_bytes)
        )
        if not pkey:
            lib.ERR_clear_error()
            raise NotaryError('Failed to load ML-DSA-65 private key')
        mctx = lib.EVP_MD_CTX_new()
        if not mctx:
            lib.EVP_PKEY_free(pkey)
            lib.ERR_clear_error()
            raise NotaryError('Failed to allocate OpenSSL EVP_MD_CTX')
        try:
            if lib.EVP_DigestSignInit_ex(mctx, None, None, None, None, pkey, None) != 1:
                lib.ERR_clear_error()
                raise NotaryError('ML-DSA-65 DigestSignInit failed')
            sig_len = ctypes.c_size_t(0)
            if lib.EVP_DigestSign(mctx, None, ctypes.byref(sig_len), message, len(message)) != 1:
                lib.ERR_clear_error()
                raise NotaryError('ML-DSA-65 DigestSign size query failed')
            if sig_len.value != MLDSA65_SIGNATURE_BYTES:
                raise NotaryError(f'Unexpected ML-DSA-65 signature size: {sig_len.value}')
            sig_buf = ctypes.create_string_buffer(sig_len.value)
            if lib.EVP_DigestSign(mctx, sig_buf, ctypes.byref(sig_len), message, len(message)) != 1:
                lib.ERR_clear_error()
                raise NotaryError('ML-DSA-65 DigestSign failed')
            if sig_len.value != MLDSA65_SIGNATURE_BYTES:
                raise NotaryError(f'Unexpected ML-DSA-65 signature output size: {sig_len.value}')
            return sig_buf.raw
        finally:
            lib.EVP_MD_CTX_free(mctx)
            lib.EVP_PKEY_free(pkey)

    def verify(self, pub_bytes: bytes, sig_bytes: bytes, message: bytes) -> None:
        """Verify an ML-DSA-65 signature against a raw 1952-byte public key."""
        if len(pub_bytes) != MLDSA65_PUBLIC_KEY_BYTES or len(sig_bytes) != MLDSA65_SIGNATURE_BYTES:
            raise NotaryError('Invalid ML-DSA-65 public key or signature length')
        lib = self._lib
        lib.ERR_clear_error()
        pkey = lib.EVP_PKEY_new_raw_public_key_ex(
            None, b'ML-DSA-65', None, pub_bytes, len(pub_bytes)
        )
        if not pkey:
            lib.ERR_clear_error()
            raise NotaryError('Malformed ML-DSA-65 public key')
        mctx = lib.EVP_MD_CTX_new()
        if not mctx:
            lib.EVP_PKEY_free(pkey)
            lib.ERR_clear_error()
            raise NotaryError('Failed to allocate OpenSSL EVP_MD_CTX')
        try:
            if lib.EVP_DigestVerifyInit_ex(mctx, None, None, None, None, pkey, None) != 1:
                lib.ERR_clear_error()
                raise NotaryError('ML-DSA-65 DigestVerifyInit failed')
            rc = lib.EVP_DigestVerify(mctx, sig_bytes, len(sig_bytes), message, len(message))
            if rc != 1:
                lib.ERR_clear_error()
                raise NotaryError('Invalid ML-DSA-65 signature')
        finally:
            lib.EVP_MD_CTX_free(mctx)
            lib.EVP_PKEY_free(pkey)


def _get_mldsa65() -> _OpenSSLMldsa65:
    """Locate and cache an OpenSSL 3.5+ libcrypto instance supporting ML-DSA-65."""
    global _CACHED_MLDSA65
    has_override = 'NOTARY_OPENSSL_LIBCRYPTO' in os.environ
    override = os.environ.get('NOTARY_OPENSSL_LIBCRYPTO') if has_override else None
    cache_key = f'override:{override}' if has_override else None
    if _CACHED_MLDSA65 is not None and _CACHED_MLDSA65[0] == cache_key:
        return _CACHED_MLDSA65[1]

    if has_override:
        if not override or not override.strip():
            raise NotaryError('NOTARY_OPENSSL_LIBCRYPTO is set but empty')
        try:
            inst = _OpenSSLMldsa65(override)
        except (OSError, AttributeError, NotaryError) as exc:
            raise NotaryError(f'Failed to load OpenSSL ML-DSA-65 from {override}: {exc}') from exc
        _CACHED_MLDSA65 = (cache_key, inst)
        return inst

    candidates: list[str] = []
    found = ctypes.util.find_library('crypto')
    if found:
        candidates.append(found)
    if os.name == 'nt':
        candidates.extend([
            r'C:\Program Files\Git\mingw64\bin\libcrypto-3-x64.dll',
            r'C:\Program Files\OpenSSL-Win64\bin\libcrypto-3-x64.dll',
            'libcrypto-3-x64.dll',
        ])
    else:
        candidates.extend(['libcrypto.so.3', 'libcrypto.3.dylib', 'libcrypto.so'])

    errors: list[str] = []
    seen: set[str] = set()
    for cand in candidates:
        if not cand or cand in seen:
            continue
        seen.add(cand)
        if os.path.isabs(cand) and not Path(cand).exists():
            continue
        try:
            inst = _OpenSSLMldsa65(cand)
            _CACHED_MLDSA65 = (None, inst)
            return inst
        except (OSError, AttributeError, NotaryError) as exc:
            errors.append(f'{cand}: {exc}')

    raise NotaryError(
        'OpenSSL 3.5+ libcrypto with ML-DSA-65 is required for hybrid signatures'
        + (f' ({"; ".join(errors)})' if errors else '')
    )


def digest_core(value: object, tag: str | None = None) -> str:
    """Return a domain-prefixed sha256 identifier over canonical JSON."""
    prefix = b'' if tag is None else tag.encode('utf-8') + b'\x00'
    return 'sha256:' + hashlib.sha256(prefix + canonical(value)).hexdigest()


def _decode_canonical_b64(encoded: str, label: str) -> bytes:
    if type(encoded) is not str:
        raise NotaryError(f'Noncanonical Base64 {label}')
    try:
        raw = base64.b64decode(encoded.encode('ascii'), validate=True)
    except Exception as exc:
        raise NotaryError(f'Invalid Base64 {label}') from exc
    if base64.b64encode(raw).decode('ascii') != encoded:
        raise NotaryError(f'Noncanonical Base64 {label}')
    return raw


def _apply_owner_acl(path: Path) -> None:
    if os.name == 'nt':
        account = subprocess.check_output(['whoami'], text=True).strip()
        subprocess.run(
            ['icacls', str(path), '/inheritance:r', '/grant:r', account + ':F'],
            check=True,
            stdout=subprocess.DEVNULL,
        )


def compute_auditor_fingerprint(
    ed25519_pub: bytes, pq_pub: bytes | None, signature_scheme: str
) -> str:
    """Compute SHA-256 auditor key fingerprint (composite for hybrid, raw for classical)."""
    if len(ed25519_pub) != ED25519_PUBLIC_KEY_BYTES:
        raise NotaryError('Auditor fingerprint requires 32-byte Ed25519 public key')
    if signature_scheme == HYBRID_SCHEME:
        if pq_pub is None or len(pq_pub) != MLDSA65_PUBLIC_KEY_BYTES:
            raise NotaryError('Hybrid auditor fingerprint requires 1952-byte ML-DSA-65 public key')
        return hashlib.sha256(HYBRID_KEY_DOMAIN + ed25519_pub + pq_pub).hexdigest()
    if signature_scheme == CLASSICAL_SCHEME:
        if pq_pub is not None:
            raise NotaryError('Classical ed25519 scheme forbids pq_public_key')
        return hashlib.sha256(ed25519_pub).hexdigest()
    raise NotaryError(f'Unsupported auditor signature_scheme: {signature_scheme!r}')


def protected_auditor_key(path: Path, signature_scheme: str = HYBRID_SCHEME) -> dict:
    """Create or load an ACL-protected auditor keypair (`ed25519+ml-dsa-65` by default)."""
    if signature_scheme == CLASSICAL_SCHEME:
        ed_key = protected_key(path, provider=True)
        ed_pub = ed_key.public_key().public_bytes(
            serialization.Encoding.Raw, serialization.PublicFormat.Raw
        )
        return {
            'signature_scheme': CLASSICAL_SCHEME,
            'ed25519_key': ed_key,
            'ed25519_public': ed_pub,
            'mldsa65_private': None,
            'mldsa65_public': None,
            'key_fingerprint': compute_auditor_fingerprint(ed_pub, None, CLASSICAL_SCHEME),
        }
    if signature_scheme != HYBRID_SCHEME:
        raise NotaryError(f'Unsupported auditor signature_scheme: {signature_scheme!r}')

    mldsa = _get_mldsa65()
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        ed_key = Ed25519PrivateKey.generate()
        ed_pem = ed_key.private_bytes(
            serialization.Encoding.PEM,
            serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption(),
        ).decode('utf-8')
        pq_priv, pq_pub = mldsa.keygen()
        key_doc = {
            'schema': HYBRID_KEY_SCHEMA,
            'signature_scheme': HYBRID_SCHEME,
            'ed25519_private_pem': ed_pem,
            'mldsa65_private_b64': base64.b64encode(pq_priv).decode('ascii'),
            'mldsa65_public_b64': base64.b64encode(pq_pub).decode('ascii'),
        }
        payload = canonical(key_doc)
        fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        with os.fdopen(fd, 'wb') as stream:
            stream.write(payload)
        _apply_owner_acl(path)

    doc = load(path)
    expected_keys = {
        'schema',
        'signature_scheme',
        'ed25519_private_pem',
        'mldsa65_private_b64',
        'mldsa65_public_b64',
    }
    if type(doc) is not dict or set(doc) != expected_keys:
        raise NotaryError('Malformed hybrid auditor key file')
    if doc['schema'] != HYBRID_KEY_SCHEMA or doc['signature_scheme'] != HYBRID_SCHEME:
        raise NotaryError('Hybrid auditor key schema or scheme mismatch')
    if type(doc['ed25519_private_pem']) is not str:
        raise NotaryError('Malformed Ed25519 PEM in hybrid key file')
    try:
        ed_key = serialization.load_pem_private_key(
            doc['ed25519_private_pem'].encode('utf-8'), password=None
        )
    except Exception as exc:
        raise NotaryError('Malformed Ed25519 private key in hybrid key file') from exc
    if not isinstance(ed_key, Ed25519PrivateKey):
        raise NotaryError('Expected Ed25519 private key in hybrid key file')
    ed_pub = ed_key.public_key().public_bytes(
        serialization.Encoding.Raw, serialization.PublicFormat.Raw
    )
    pq_priv = _decode_canonical_b64(doc['mldsa65_private_b64'], 'mldsa65_private_b64')
    pq_pub = _decode_canonical_b64(doc['mldsa65_public_b64'], 'mldsa65_public_b64')
    if len(pq_priv) != MLDSA65_PRIVATE_KEY_BYTES or len(pq_pub) != MLDSA65_PUBLIC_KEY_BYTES:
        raise NotaryError('Corrupted ML-DSA-65 key length in hybrid key file')

    # Self-test both loaded keys so mismatched public/private key files fail closed
    probe = b'theorem-notary/hybrid-auditor-key-selftest\x00'
    ed_sig = ed_key.sign(probe)
    try:
        ed_key.public_key().verify(ed_sig, probe)
    except InvalidSignature as exc:
        raise NotaryError('Ed25519 self-test failed on hybrid key') from exc
    pq_sig = mldsa.sign(pq_priv, probe)
    mldsa.verify(pq_pub, pq_sig, probe)

    return {
        'signature_scheme': HYBRID_SCHEME,
        'ed25519_key': ed_key,
        'ed25519_public': ed_pub,
        'mldsa65_private': pq_priv,
        'mldsa65_public': pq_pub,
        'key_fingerprint': compute_auditor_fingerprint(ed_pub, pq_pub, HYBRID_SCHEME),
    }


def _resolve_mathlib_lean_path() -> str:
    """Resolve and cache prebuilt Mathlib + dependency .olean directories via `lake env`."""
    global _CACHED_MATHLIB_PATH
    if _CACHED_MATHLIB_PATH is None:
        clean_env = {k: v for k, v in os.environ.items() if k != 'LEAN_PATH'}
        proc = subprocess.run(
            ['lake', 'env', sys.executable, '-c', 'import os; print(os.environ.get("LEAN_PATH", ""))'],
            cwd=ROOT,
            env=clean_env,
            capture_output=True,
            encoding='utf-8',
            errors='replace',
            check=True,
        )
        _CACHED_MATHLIB_PATH = proc.stdout.strip()
        if not _CACHED_MATHLIB_PATH:
            raise NotaryError('Failed to resolve LEAN_PATH from lake env')
    return _CACHED_MATHLIB_PATH


def build_lean_env(extra_dirs: list[Path], include_mathlib: bool = False) -> tuple[Path, dict[str, str]]:
    """Return trusted `lean` executable path and a controlled `LEAN_PATH` environment."""
    binary = lean_binary()
    stdlib = (binary.parent.parent / 'lib/lean').resolve()
    parts = [str(p.resolve()) for p in extra_dirs]
    if include_mathlib:
        parts.extend(p for p in _resolve_mathlib_lean_path().split(os.pathsep) if p)
    if str(stdlib) not in parts:
        parts.append(str(stdlib))
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(parts)
    return binary, env


def _validate_module_names(modules: list[str]) -> None:
    if type(modules) is not list or not modules:
        raise NotaryError('Statement modules must be a non-empty list')
    for mod in modules:
        if type(mod) is not str or not _MODULE_RE.fullmatch(mod):
            raise NotaryError(f'Invalid Lean module name: {mod!r}')
        if mod == 'NotaryPremise' or mod.startswith('NotaryPremise.'):
            raise NotaryError(f'Interface statement_modules cannot use reserved NotaryPremise namespace: {mod}')


def _validate_declarations(declarations: list[dict]) -> list[dict]:
    if type(declarations) is not list or not declarations:
        raise NotaryError('Attestation must export at least one declaration')
    seen_decls: set[str] = set()
    seen_premises: set[str] = set()
    normalized: list[dict] = []
    for entry in declarations:
        if type(entry) is not dict or set(entry) != {
            'declaration',
            'premise_name',
            'signature',
            'universe_params',
        }:
            raise NotaryError('Unsupported declaration record in attestation')
        decl = entry['declaration']
        premise = entry['premise_name']
        sig = entry['signature']
        u_params = entry['universe_params']
        if type(decl) is not str or not _MODULE_RE.fullmatch(decl):
            raise NotaryError(f'Invalid declaration name: {decl!r}')
        if type(premise) is not str or not _PREMISE_RE.fullmatch(premise):
            raise NotaryError(f'Premise name must belong to NotaryPremise namespace: {premise!r}')
        if type(sig) is not str or not sig.strip():
            raise NotaryError('Declaration signature must be non-empty')
        if any(tok in sig for tok in ('\n', '\r', ':=')):
            raise NotaryError('Declaration signature must be single-line and free of :=')
        if type(u_params) is not list or not all(
            type(u) is str and _IDENT_RE.fullmatch(u) for u in u_params
        ):
            raise NotaryError('Invalid universe parameter list')
        if decl in seen_decls or premise in seen_premises:
            raise NotaryError('Duplicate exported declaration or premise name')
        seen_decls.add(decl)
        seen_premises.add(premise)
        normalized.append(entry)
    return sorted(normalized, key=lambda x: x['premise_name'])


def sign_attestation(
    *,
    interface_dir: Path,
    interface_files: list[str],
    statement_modules: list[str],
    declarations: list[dict],
    source_bundle_id: str,
    source_replay_digest: str,
    allowed_axioms: list[str],
    auditor_key_path: Path,
    auditor_name: str,
    stub_module: str,
    mathlib_commit: str | None = None,
    transitive_premises: list[dict] | None = None,
    signature_scheme: str = HYBRID_SCHEME,
) -> dict:
    """Create and sign a Level 2 portable auditor attestation (`ed25519+ml-dsa-65` default)."""
    _validate_module_names(statement_modules)
    if (
        type(stub_module) is not str
        or not stub_module.startswith('NotaryPremise.')
        or not _MODULE_RE.fullmatch(stub_module)
    ):
        raise NotaryError(f'Invalid NotaryPremise stub module: {stub_module!r}')
    if not _HASH_RE.fullmatch(source_bundle_id) or not _HASH_RE.fullmatch(source_replay_digest):
        raise NotaryError('Source bundle and replay digests must use sha256:<64 hex>')
    decls = _validate_declarations(declarations)
    inv = inventory(interface_dir, interface_files)
    key_bundle = protected_auditor_key(auditor_key_path, signature_scheme=signature_scheme)
    ed_key = key_bundle['ed25519_key']
    ed_pub = key_bundle['ed25519_public']
    pq_priv = key_bundle['mldsa65_private']
    pq_pub = key_bundle['mldsa65_public']
    fingerprint = key_bundle['key_fingerprint']
    trans = sorted(transitive_premises or [], key=lambda x: (x['attestation_id'], x['premise_name']))
    core = {
        'schema': ATTESTATION_SCHEMA,
        'profile': ATTESTATION_PROFILE,
        'toolchain': TOOLCHAIN,
        'mathlib_commit': mathlib_commit,
        'source_bundle_id': source_bundle_id,
        'source_replay_digest': source_replay_digest,
        'statement_modules': sorted(statement_modules),
        'stub_module': stub_module,
        'interface_files': inv,
        'declarations': decls,
        'allowed_axioms': sorted(allowed_axioms),
        'transitive_premises': trans,
        'kernel_replayed': True,
        'auditor': {
            'role': 'trusted-auditor',
            'display_name': auditor_name,
            'signature_scheme': signature_scheme,
            'public_key': base64.b64encode(ed_pub).decode('ascii'),
            'pq_public_key': base64.b64encode(pq_pub).decode('ascii') if pq_pub is not None else None,
            'key_fingerprint': fingerprint,
        },
    }
    encoded_core = canonical(core)
    if signature_scheme == HYBRID_SCHEME:
        ed_sig = ed_key.sign(HYBRID_ED25519_DOMAIN + encoded_core)
        pq_sig = _get_mldsa65().sign(pq_priv, HYBRID_MLDSA65_DOMAIN + encoded_core)
        pq_sig_b64: str | None = base64.b64encode(pq_sig).decode('ascii')
    elif signature_scheme == CLASSICAL_SCHEME:
        ed_sig = ed_key.sign(CLASSICAL_ED25519_DOMAIN + encoded_core)
        pq_sig_b64 = None
    else:
        raise NotaryError(f'Unsupported auditor signature_scheme: {signature_scheme!r}')
    return {
        'attestation_id': digest_core(core, 'attestation'),
        'core': core,
        'signature': base64.b64encode(ed_sig).decode('ascii'),
        'pq_signature': pq_sig_b64,
    }


def _collect_actual_files(folder: Path) -> set[str]:
    return {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}


def verify_attestation_envelope(
    att: dict,
    interface_dir: Path,
    trusted_auditors: set[str],
    policy_axioms: set[str],
    attested_store: dict[str, tuple[dict, Path]] | None = None,
    _visited: set[str] | None = None,
    require_pqc: bool = True,
) -> dict:
    """Cryptographically and policy-verify an attestation and return authorized premises + schemes."""
    visited = set() if _visited is None else set(_visited)
    if type(att) is not dict or set(att) != {'attestation_id', 'core', 'signature', 'pq_signature'}:
        raise NotaryError('Unsupported attestation envelope fields')
    core = att['core']
    expected_core_keys = {
        'schema',
        'profile',
        'toolchain',
        'mathlib_commit',
        'source_bundle_id',
        'source_replay_digest',
        'statement_modules',
        'stub_module',
        'interface_files',
        'declarations',
        'allowed_axioms',
        'transitive_premises',
        'kernel_replayed',
        'auditor',
    }
    if type(core) is not dict or set(core) != expected_core_keys:
        raise NotaryError('Unsupported attestation core fields')
    if core['schema'] != ATTESTATION_SCHEMA:
        raise NotaryError(f"Unsupported attestation schema: {core['schema']!r}")
    if core['profile'] != ATTESTATION_PROFILE or core['toolchain'] != TOOLCHAIN:
        raise NotaryError('Attestation profile or toolchain mismatch')
    if (
        core['mathlib_commit'] is not None
        and (type(core['mathlib_commit']) is not str or not core['mathlib_commit'].strip())
    ):
        raise NotaryError('Invalid mathlib_commit field in attestation')
    if (
        type(core['source_bundle_id']) is not str
        or not _HASH_RE.fullmatch(core['source_bundle_id'])
        or type(core['source_replay_digest']) is not str
        or not _HASH_RE.fullmatch(core['source_replay_digest'])
    ):
        raise NotaryError('Source bundle and replay digests must use sha256:<64 hex>')
    if core['kernel_replayed'] is not True:
        raise NotaryError('Attestation missing Level 3 kernel replay flag')
    if att['attestation_id'] != digest_core(core, 'attestation'):
        raise NotaryError('Attestation digest mismatch')
    _validate_module_names(core['statement_modules'])
    stub_mod = core['stub_module']
    if (
        type(stub_mod) is not str
        or not stub_mod.startswith('NotaryPremise.')
        or not _MODULE_RE.fullmatch(stub_mod)
    ):
        raise NotaryError('Malformed NotaryPremise stub module name')
    _validate_declarations(core['declarations'])

    # Axiom policy enforcement
    if not policy_axioms <= set(ALLOWED_STANDARD_AXIOMS):
        raise NotaryError('Consumer policy permits non-standard foundation axioms')
    att_axioms = core['allowed_axioms']
    if (
        type(att_axioms) is not list
        or not all(type(a) is str for a in att_axioms)
        or not set(att_axioms) <= policy_axioms
    ):
        raise NotaryError('Attestation permits axioms outside consumer policy')

    # Auditor signature & key trust check (AND-composition for hybrid scheme)
    auditor = core['auditor']
    expected_auditor_keys = {
        'role',
        'display_name',
        'signature_scheme',
        'public_key',
        'pq_public_key',
        'key_fingerprint',
    }
    if type(auditor) is not dict or set(auditor) != expected_auditor_keys:
        raise NotaryError('Malformed auditor metadata')
    if auditor['role'] != 'trusted-auditor' or type(auditor['display_name']) is not str:
        raise NotaryError('Malformed auditor role or display name')
    scheme = auditor['signature_scheme']
    if scheme not in (HYBRID_SCHEME, CLASSICAL_SCHEME):
        raise NotaryError(f'Unsupported auditor signature_scheme: {scheme!r}')
    if require_pqc and scheme != HYBRID_SCHEME:
        raise NotaryError(f'Post-quantum hybrid signature required, got {scheme!r}')

    ed_pub = _decode_canonical_b64(auditor['public_key'], 'auditor public_key')
    ed_sig = _decode_canonical_b64(att['signature'], 'attestation signature')
    if len(ed_pub) != ED25519_PUBLIC_KEY_BYTES or len(ed_sig) != ED25519_SIGNATURE_BYTES:
        raise NotaryError('Invalid Ed25519 public key or signature length')

    encoded_core = canonical(core)
    if scheme == HYBRID_SCHEME:
        if auditor['pq_public_key'] is None or att['pq_signature'] is None:
            raise NotaryError('Hybrid attestation missing ML-DSA-65 public key or signature')
        pq_pub = _decode_canonical_b64(auditor['pq_public_key'], 'auditor pq_public_key')
        pq_sig = _decode_canonical_b64(att['pq_signature'], 'attestation pq_signature')
        fingerprint = compute_auditor_fingerprint(ed_pub, pq_pub, HYBRID_SCHEME)
        if auditor['key_fingerprint'] != fingerprint:
            raise NotaryError('Auditor public_key fingerprint mismatch')
        if fingerprint not in trusted_auditors:
            raise NotaryError(f'Untrusted auditor key fingerprint: {fingerprint}')
        try:
            Ed25519PublicKey.from_public_bytes(ed_pub).verify(
                ed_sig, HYBRID_ED25519_DOMAIN + encoded_core
            )
        except InvalidSignature as exc:
            raise NotaryError('Invalid auditor Ed25519 signature') from exc
        _get_mldsa65().verify(pq_pub, pq_sig, HYBRID_MLDSA65_DOMAIN + encoded_core)
    else:
        if auditor['pq_public_key'] is not None or att['pq_signature'] is not None:
            raise NotaryError('Classical ed25519 attestation cannot carry ML-DSA-65 fields')
        fingerprint = compute_auditor_fingerprint(ed_pub, None, CLASSICAL_SCHEME)
        if auditor['key_fingerprint'] != fingerprint:
            raise NotaryError('Auditor public_key fingerprint mismatch')
        if fingerprint not in trusted_auditors:
            raise NotaryError(f'Untrusted auditor key fingerprint: {fingerprint}')
        try:
            Ed25519PublicKey.from_public_bytes(ed_pub).verify(
                ed_sig, CLASSICAL_ED25519_DOMAIN + encoded_core
            )
        except InvalidSignature as exc:
            raise NotaryError('Invalid auditor Ed25519 signature') from exc

    # Strict interface file inventory check (only declared Lean interface files, exact SHA-256)
    declared_files = core['interface_files']
    if type(declared_files) is not list or not declared_files:
        raise NotaryError('Attestation missing interface_files')
    rel_paths = []
    for item in declared_files:
        if type(item) is not dict or set(item) != {'path', 'sha256'}:
            raise NotaryError('Malformed interface file entry')
        rel = item['path']
        if not rel.endswith('.lean'):
            raise NotaryError(f'Interface package may contain only .lean files, got {rel!r}')
        safe_path(interface_dir, rel)
        rel_paths.append(rel)
    if len(rel_paths) != len(set(rel_paths)) or declared_files != inventory(interface_dir, rel_paths):
        raise NotaryError('Small interface SHA-256 inventory mismatch')
    if _collect_actual_files(interface_dir) != set(rel_paths):
        raise NotaryError('Unexpected or missing files in small interface directory')

    # Recursive verification of declared transitive premises
    att_id = att['attestation_id']
    if att_id in visited:
        raise NotaryError('Cycle detected in transitive attestation premises')
    visited.add(att_id)
    direct_premises = {d['premise_name'] for d in core['declarations']}
    authorized_premises = set(direct_premises)
    schemes_used: set[str] = {scheme}
    store = attested_store or {}
    trans = core['transitive_premises']
    if type(trans) is not list:
        raise NotaryError('Malformed transitive_premises field')
    for dep in trans:
        if type(dep) is not dict or set(dep) != {'attestation_id', 'premise_name'}:
            raise NotaryError('Malformed transitive premise reference')
        dep_id = dep['attestation_id']
        if type(dep_id) is not str or type(dep['premise_name']) is not str:
            raise NotaryError('Malformed transitive premise reference')
        if dep_id not in store:
            raise NotaryError(f'Missing transitive attestation for premise {dep["premise_name"]}')
        dep_att, dep_dir = store[dep_id]
        if type(dep_att) is not dict or dep_att.get('attestation_id') != dep_id:
            raise NotaryError(f'Transitive attestation store ID mismatch for {dep_id}')
        sub_auth = verify_attestation_envelope(
            dep_att,
            dep_dir,
            trusted_auditors,
            policy_axioms,
            store,
            visited,
            require_pqc=require_pqc,
        )
        if dep['premise_name'] not in sub_auth['direct_premises']:
            raise NotaryError(
                f'Transitive attestation {dep_id} does not directly export {dep["premise_name"]}'
            )
        authorized_premises |= sub_auth['premises']
        schemes_used |= sub_auth['signature_schemes']
    return {
        'direct_premises': direct_premises,
        'premises': authorized_premises,
        'signature_schemes': schemes_used,
    }


def generate_premise_stub(att: dict) -> str:
    """Emit the controlled `NotaryPremise.<Mod>` Lean stub for an attested interface."""
    core = att['core']
    imports = '\n'.join(f'import {m}' for m in core['statement_modules'])
    lines = [
        imports,
        '',
        'namespace NotaryPremise',
        '',
        f'/-- Attested premise stub for `{att["attestation_id"]}` '
        f'(auditor `{core["auditor"]["key_fingerprint"][:12]}`, '
        f'scheme `{core["auditor"]["signature_scheme"]}`). -/',
    ]
    for decl in core['declarations']:
        short = decl['premise_name'].split('.', 1)[1]
        u_params = decl['universe_params']
        u_suffix = f".{{{', '.join(u_params)}}}" if u_params else ''
        lines.append(f'axiom {short}{u_suffix} : {decl["signature"]}')
    lines.extend(['', 'end NotaryPremise', ''])
    return '\n'.join(lines)


def _copy_lean_sources(src_dir: Path, rel_paths: list[str], dest_src_root: Path) -> None:
    for rel in rel_paths:
        src_file = safe_path(src_dir, rel)
        target = safe_path(dest_src_root, rel)
        if target.exists():
            if sha256(target) != sha256(src_file):
                raise NotaryError(f'Conflicting interface file path: {rel}')
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_file, target)


def compile_and_audit_downstream(
    *,
    attestations: list[tuple[dict, Path]],
    downstream_modules: list[tuple[str, Path, str]],
    target_declarations: list[str],
    trusted_auditors: set[str],
    policy_axioms: set[str],
    work_dir: Path,
    attested_store: dict[str, tuple[dict, Path]] | None = None,
    include_mathlib: bool = False,
    require_pqc: bool = True,
) -> dict:
    """Verify attestations, compile small interfaces + stubs + downstream with `--trust=0`, and audit axioms."""
    if not attestations:
        raise NotaryError('At least one verified attestation is required')
    if not policy_axioms <= set(ALLOWED_STANDARD_AXIOMS):
        raise NotaryError('Consumer policy permits non-standard foundation axioms')
    if type(target_declarations) is not list or not target_declarations:
        raise NotaryError('target_declarations must be a non-empty list')
    for target in target_declarations:
        if type(target) is not str or not _MODULE_RE.fullmatch(target):
            raise NotaryError(f'Invalid target declaration name: {target!r}')

    env_start = time.monotonic()
    binary, env = build_lean_env([work_dir / 'objects'], include_mathlib=include_mathlib)
    env_resolve_ms = round((time.monotonic() - env_start) * 1000)

    start = time.monotonic()
    src_root = work_dir / 'src'
    obj_root = work_dir / 'objects'
    if src_root.exists():
        shutil.rmtree(src_root)
    if obj_root.exists():
        shutil.rmtree(obj_root)
    src_root.mkdir(parents=True, exist_ok=True)
    obj_root.mkdir(parents=True, exist_ok=True)

    authorized_premises: set[str] = set()
    iface_modules: list[str] = []
    stub_modules: list[str] = []
    imported_modules: list[str] = []
    compile_plan: list[tuple[str, Path]] = []
    seen_stubs: set[str] = set()

    store = dict(attested_store or {})
    for att, iface_dir in attestations:
        store[att['attestation_id']] = (att, iface_dir)

    seen_iface_att: set[str] = set()

    def _stage_transitive_interfaces(att_obj: dict, dir_obj: Path) -> None:
        aid = att_obj['attestation_id']
        if aid in seen_iface_att:
            return
        seen_iface_att.add(aid)
        core_obj = att_obj['core']
        for dep in core_obj['transitive_premises']:
            dep_att, dep_dir = store[dep['attestation_id']]
            _stage_transitive_interfaces(dep_att, dep_dir)
        _copy_lean_sources(dir_obj, [f['path'] for f in core_obj['interface_files']], src_root)
        for mod in core_obj['statement_modules']:
            if mod not in iface_modules:
                iface_modules.append(mod)
            lean_file = safe_path(src_root, mod.replace('.', '/') + '.lean')
            if not lean_file.exists():
                raise NotaryError(f'Missing interface module file for {mod}')
            if all(m != mod for m, _ in compile_plan):
                compile_plan.append((mod, lean_file))

    for att, iface_dir in attestations:
        res = verify_attestation_envelope(
            att,
            iface_dir,
            trusted_auditors,
            policy_axioms,
            store,
            require_pqc=require_pqc,
        )
        authorized_premises |= res['direct_premises']
        _stage_transitive_interfaces(att, iface_dir)
        core = att['core']
        stub_mod = core['stub_module']
        if stub_mod in seen_stubs:
            raise NotaryError(f'Duplicate NotaryPremise stub module: {stub_mod}')
        seen_stubs.add(stub_mod)
        stub_modules.append(stub_mod)
        stub_path = safe_path(src_root, stub_mod.replace('.', '/') + '.lean')
        if stub_path.exists():
            raise NotaryError(f'Stub module collides with interface file: {stub_mod}')
        stub_path.parent.mkdir(parents=True, exist_ok=True)
        stub_path.write_text(generate_premise_stub(att), encoding='utf-8')
        compile_plan.append((stub_mod, stub_path))
        imported_modules.append(stub_mod)

    downstream_inv_entries: list[dict] = []
    planned_mods = {m for m, _ in compile_plan}
    for mod, file_path, rel in downstream_modules:
        if type(mod) is not str or not _MODULE_RE.fullmatch(mod):
            raise NotaryError(f'Invalid downstream module name: {mod!r}')
        if mod == 'NotaryPremise' or mod.startswith('NotaryPremise.'):
            raise NotaryError(f'Downstream module cannot use reserved NotaryPremise namespace: {mod}')
        expected_rel = mod.replace('.', '/') + '.lean'
        if rel != expected_rel:
            raise NotaryError(f'Downstream module path mismatch: expected {expected_rel}, got {rel}')
        if mod in iface_modules or mod in planned_mods:
            raise NotaryError(f'Downstream module collides with attested/planned module: {mod}')
        dest = safe_path(src_root, rel)
        if dest.exists():
            raise NotaryError(f'Downstream module collides with staged file: {rel}')
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(file_path, dest)
        downstream_inv_entries.append({'path': rel, 'sha256': sha256(dest)})
        compile_plan.append((mod, dest))
        planned_mods.add(mod)
        imported_modules.append(mod)

    stdlib_dir = (binary.parent.parent / 'lib/lean').resolve()
    base_search_dirs = [
        Path(p).resolve()
        for p in env['LEAN_PATH'].split(os.pathsep)
        if p and Path(p).resolve() != obj_root.resolve()
    ]
    if stdlib_dir not in base_search_dirs:
        base_search_dirs.append(stdlib_dir)
    for mod, _ in compile_plan:
        mod_rel = mod.replace('.', '/')
        for ext in ('.olean', '.olean.server', '.olean.private'):
            rel_olean = Path(mod_rel + ext)
            for base_dir in base_search_dirs:
                if (base_dir / rel_olean).exists():
                    raise NotaryError(f'Module shadows trusted search path: {mod}')

    compile_start = time.monotonic()
    built_oleans: list[dict] = []
    for mod, lean_file in compile_plan:
        olean_rel = 'objects/' + mod.replace('.', '/') + '.olean'
        olean_path = work_dir / olean_rel
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            [str(binary), '--trust=0', '-o', str(olean_path), str(lean_file)],
            cwd=src_root,
            env=env,
            capture_output=True,
            encoding='utf-8',
            errors='replace',
        )
        if proc.returncode:
            raise NotaryError(f'lean --trust=0 failed compiling {mod}: {proc.stdout}\n{proc.stderr}')
        built_oleans.append({'path': olean_rel, 'sha256': sha256(olean_path)})

    actual_obj_files = {
        p.relative_to(work_dir).as_posix() for p in obj_root.rglob('*') if p.is_file()
    }
    if actual_obj_files != {entry['path'] for entry in built_oleans}:
        raise NotaryError('Unexpected artifacts left in build objects directory')

    compile_ms = round((time.monotonic() - compile_start) * 1000)
    audit_start = time.monotonic()
    audit_lean = work_dir / 'audit_axioms.lean'
    audit_lean.write_text(_AUDIT_LEAN_SOURCE, encoding='utf-8')
    all_audit_imports = list(dict.fromkeys([*iface_modules, *imported_modules]))
    audit_proc = subprocess.run(
        [
            str(binary),
            '--run',
            str(audit_lean),
            ','.join(all_audit_imports),
            ','.join(iface_modules),
            ','.join(target_declarations),
            ','.join(stub_modules),
        ],
        cwd=work_dir,
        env=env,
        capture_output=True,
        encoding='utf-8',
        errors='replace',
    )
    if audit_proc.returncode:
        raise NotaryError(f'Axiom ledger audit failed: {audit_proc.stdout}\n{audit_proc.stderr}')
    try:
        audit_data = json.loads(audit_proc.stdout.strip().splitlines()[-1])
    except Exception as exc:
        raise NotaryError(f'Malformed axiom audit JSON: {audit_proc.stdout}') from exc

    for decl_name, axs in audit_data['iface_axioms'].items():
        if not set(axs) <= policy_axioms:
            raise NotaryError(
                f'Small interface declaration {decl_name} introduces forbidden axiom(s): {axs}'
            )

    allowed_set = set(policy_axioms) | set(authorized_premises)
    ledger: dict[str, list[str]] = {}
    for target in target_declarations:
        axs = audit_data['target_axioms'].get(target)
        if axs is None:
            raise NotaryError(f'Missing audited declaration: {target}')
        disallowed = set(axs) - allowed_set
        if disallowed:
            raise NotaryError(
                f'Unauthorized or uncovered axiom(s) in {target}: {sorted(disallowed)}'
            )
        ledger[target] = sorted(set(axs))

    audit_ms = round((time.monotonic() - audit_start) * 1000)
    elapsed_ms = round((time.monotonic() - start) * 1000)
    return {
        'wall_ms': elapsed_ms,
        'env_resolve_ms': env_resolve_ms,
        'compile_ms': compile_ms,
        'audit_ms': audit_ms,
        'trusted_foundation_axioms': sorted(policy_axioms),
        'authorized_premises': sorted(authorized_premises),
        'ledger': ledger,
        'built_oleans': sorted(built_oleans, key=lambda x: x['path']),
        'downstream_inventory': sorted(downstream_inv_entries, key=lambda x: x['path']),
    }


def _collect_attestation_schemes(
    attestations: list[tuple[dict, Path]],
    attested_store: dict[str, tuple[dict, Path]] | None = None,
) -> set[str]:
    """Collect signature schemes across direct and recursively stored transitive attestations."""
    store = dict(attested_store or {})
    for att, iface_dir in attestations:
        store[att['attestation_id']] = (att, iface_dir)
    schemes: set[str] = set()
    visited: set[str] = set()

    def _walk(att_obj: dict) -> None:
        aid = att_obj['attestation_id']
        if aid in visited:
            return
        visited.add(aid)
        core = att_obj['core']
        scheme = core['auditor']['signature_scheme']
        if scheme not in (HYBRID_SCHEME, CLASSICAL_SCHEME):
            raise NotaryError(f'Unsupported auditor signature_scheme: {scheme!r}')
        schemes.add(scheme)
        for dep in core['transitive_premises']:
            if type(dep) is not dict or set(dep) != {'attestation_id', 'premise_name'}:
                raise NotaryError('Malformed transitive premise reference')
            dep_id = dep['attestation_id']
            if type(dep_id) is not str:
                raise NotaryError('Malformed transitive premise reference')
            if dep_id not in store:
                raise NotaryError(f'Missing transitive attestation in attested_store: {dep_id}')
            dep_att, _ = store[dep_id]
            if type(dep_att) is not dict or dep_att.get('attestation_id') != dep_id:
                raise NotaryError(f'Transitive attestation store ID mismatch for {dep_id}')
            _walk(dep_att)

    for att, _ in attestations:
        _walk(att)
    return schemes


def issue_attestation_receipt(
    *,
    attestations: list[tuple[dict, Path]],
    report: dict,
    policy_axioms: set[str],
    target_declarations: list[str],
    host_key_path: Path,
    attested_store: dict[str, tuple[dict, Path]] | None = None,
    require_pqc: bool = True,
) -> dict:
    """Sign a local HMAC-SHA256 consumer receipt after a clean Level 2 admission."""
    if not attestations:
        raise NotaryError('Attestation receipt requires at least one attestation')
    if not policy_axioms <= set(ALLOWED_STANDARD_AXIOMS):
        raise NotaryError('Consumer policy permits non-standard foundation axioms')
    if not target_declarations:
        raise NotaryError('Attestation receipt requires non-empty target_declarations')
    if report.get('trusted_foundation_axioms') != sorted(policy_axioms):
        raise NotaryError('Report trusted_foundation_axioms does not match policy')
    if set(report.get('ledger', {})) != set(target_declarations):
        raise NotaryError('Report ledger targets do not match target_declarations')
    if type(report.get('built_oleans')) is not list or not report['built_oleans']:
        raise NotaryError('Report missing built_oleans')
    expected_direct = sorted({d['premise_name'] for att, _ in attestations for d in att['core']['declarations']})
    if report.get('authorized_premises') != expected_direct:
        raise NotaryError('Report authorized_premises does not match direct attestations')

    key = protected_key(host_key_path, provider=False)
    schemes = [att['core']['auditor']['signature_scheme'] for att, _ in attestations]
    all_schemes = _collect_attestation_schemes(attestations, attested_store)
    if require_pqc and (any(s != HYBRID_SCHEME for s in schemes) or all_schemes != {HYBRID_SCHEME}):
        raise NotaryError('Cannot issue PQC receipt for non-hybrid direct or transitive attestation')
    state = {
        'schema': RECEIPT_SCHEMA,
        'profile': ATTESTATION_PROFILE,
        'toolchain': TOOLCHAIN,
        'require_pqc': require_pqc,
        'signature_schemes': schemes,
        'attestation_ids': [att['attestation_id'] for att, _ in attestations],
        'interface_inventories': [att['core']['interface_files'] for att, _ in attestations],
        'downstream_inventory': report['downstream_inventory'],
        'built_oleans': report['built_oleans'],
        'authorized_premises': report['authorized_premises'],
        'target_declarations': sorted(target_declarations),
        'policy_axioms': sorted(policy_axioms),
        'ledger': report['ledger'],
    }
    mac = hmac.new(key, RECEIPT_DOMAIN + canonical(state), hashlib.sha256).hexdigest()
    return {'state': state, 'mac': mac}


def verify_receipt_reuse(
    *,
    receipt: dict,
    attestations: list[tuple[dict, Path]],
    downstream_files: list[tuple[Path, str]],
    target_declarations: list[str],
    work_dir: Path,
    trusted_auditors: set[str],
    policy_axioms: set[str],
    host_key_path: Path,
    attested_store: dict[str, tuple[dict, Path]] | None = None,
    require_pqc: bool = True,
) -> dict:
    """Fast local reuse check after confirming zero drift across attestations, interfaces, and outputs."""
    if not attestations:
        raise NotaryError('Attestation reuse requires at least one attestation')
    if not policy_axioms <= set(ALLOWED_STANDARD_AXIOMS):
        raise NotaryError('Consumer policy permits non-standard foundation axioms')
    if not target_declarations:
        raise NotaryError('Attestation reuse requires non-empty target_declarations')

    expected_state_keys = {
        'schema',
        'profile',
        'toolchain',
        'require_pqc',
        'signature_schemes',
        'attestation_ids',
        'interface_inventories',
        'downstream_inventory',
        'built_oleans',
        'authorized_premises',
        'target_declarations',
        'policy_axioms',
        'ledger',
    }
    if type(receipt) is not dict or set(receipt) != {'state', 'mac'} or type(receipt['mac']) is not str:
        raise NotaryError('Malformed attestation receipt envelope')
    state = receipt['state']
    if type(state) is not dict or set(state) != expected_state_keys:
        raise NotaryError('Malformed attestation receipt state fields')
    if type(state['require_pqc']) is not bool:
        raise NotaryError('Malformed require_pqc flag in receipt')

    start = time.monotonic()
    key = protected_key(host_key_path, provider=False)
    expected_mac = hmac.new(key, RECEIPT_DOMAIN + canonical(state), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected_mac, receipt['mac']):
        raise NotaryError('Invalid attestation receipt MAC')
    if (
        state['schema'] != RECEIPT_SCHEMA
        or state['profile'] != ATTESTATION_PROFILE
        or state['toolchain'] != TOOLCHAIN
    ):
        raise NotaryError('Receipt schema, profile, or toolchain mismatch')
    if require_pqc and state['require_pqc'] is not True:
        raise NotaryError('Receipt was not issued under require_pqc=True')
    if state['policy_axioms'] != sorted(policy_axioms):
        raise NotaryError('Receipt policy axioms drifted')
    if state['target_declarations'] != sorted(target_declarations):
        raise NotaryError('Receipt target_declarations mismatch')
    if type(state['ledger']) is not dict or set(state['ledger']) != set(target_declarations):
        raise NotaryError('Receipt ledger targets mismatch')

    store = dict(attested_store or {})
    for att, iface_dir in attestations:
        store[att['attestation_id']] = (att, iface_dir)
    if state['attestation_ids'] != [att['attestation_id'] for att, _ in attestations]:
        raise NotaryError('Selected attestations changed since receipt issuance')
    live_schemes = [att['core']['auditor']['signature_scheme'] for att, _ in attestations]
    if state['signature_schemes'] != live_schemes:
        raise NotaryError('Receipt signature_schemes mismatch')
    if require_pqc and any(s != HYBRID_SCHEME for s in state['signature_schemes']):
        raise NotaryError('Receipt includes non-hybrid signature scheme under require_pqc=True')
    if state['interface_inventories'] != [att['core']['interface_files'] for att, _ in attestations]:
        raise NotaryError('Receipt interface_inventories mismatch')

    authorized: set[str] = set()
    for att, iface_dir in attestations:
        authorized |= verify_attestation_envelope(
            att,
            iface_dir,
            trusted_auditors,
            policy_axioms,
            store,
            require_pqc=require_pqc,
        )['direct_premises']
    if state['authorized_premises'] != sorted(authorized):
        raise NotaryError('Authorized premise closure changed')

    current_downstream = sorted(
        ({'path': rel, 'sha256': sha256(p)} for p, rel in downstream_files),
        key=lambda x: x['path'],
    )
    if state['downstream_inventory'] != current_downstream:
        raise NotaryError('Downstream Lean source changed since receipt issuance')

    if (
        type(state['built_oleans']) is not list
        or not state['built_oleans']
        or not all(
            type(e) is dict
            and set(e) == {'path', 'sha256'}
            and type(e['path']) is str
            and type(e['sha256']) is str
            and e['path'].startswith('objects/')
            for e in state['built_oleans']
        )
    ):
        raise NotaryError('Malformed built_oleans list in receipt')
    expected_obj_paths = {entry['path'] for entry in state['built_oleans']}
    if len(expected_obj_paths) != len(state['built_oleans']):
        raise NotaryError('Duplicate built_oleans entry in receipt')
    obj_root = work_dir / 'objects'
    if not obj_root.is_dir():
        raise NotaryError('Missing build objects directory for receipt reuse')
    actual_obj_files = {p.relative_to(work_dir).as_posix() for p in obj_root.rglob('*') if p.is_file()}
    if actual_obj_files != expected_obj_paths:
        raise NotaryError('Unexpected or missing artifacts in build objects directory')
    current_oleans = sorted(
        ({'path': entry['path'], 'sha256': sha256(safe_path(work_dir, entry['path']))}
         for entry in state['built_oleans']),
        key=lambda x: x['path'],
    )
    if state['built_oleans'] != current_oleans:
        raise NotaryError('Compiled downstream .olean bytes drifted since receipt issuance')

    return {
        'reused': True,
        'wall_ms': round((time.monotonic() - start) * 1000),
        'authorized_premises': state['authorized_premises'],
        'ledger': state['ledger'],
    }
