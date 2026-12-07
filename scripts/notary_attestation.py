"""Level 2 portable auditor attestations with small Lean statement interfaces."""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import time
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from notary_fetch import safe_path, sha256  # noqa: E402
from notary_protocol import canonical, inventory, lean_binary, protected_key  # noqa: E402
from theorem_notary import NotaryError, ROOT, TOOLCHAIN, load, write  # noqa: E402

ATTESTATION_SCHEMA = 'theorem-notary/auditor-attestation/v1'
ATTESTATION_PROFILE = 'theorem-notary/portable-attestation/v1'
ATTESTATION_DOMAIN = b'theorem-notary/auditor-attestation/v1\x00'
RECEIPT_SCHEMA = 'theorem-notary/attestation-receipt/v1'
RECEIPT_DOMAIN = b'theorem-notary/attestation-receipt/v1\x00'
ALLOWED_STANDARD_AXIOMS = ('Classical.choice', 'Quot.sound', 'propext')

_MODULE_RE = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*')
_PREMISE_RE = re.compile(r'^NotaryPremise\.([A-Za-z_][A-Za-z_0-9]*)$')
_IDENT_RE = re.compile(r'^[A-Za-z_][A-Za-z_0-9]*$')
_HASH_RE = re.compile(r'^sha256:[0-9a-f]{64}$')
_CACHED_MATHLIB_PATH: str | None = None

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
  if args.length < 3 then
    IO.println "usage: audit.lean <import_mods> <iface_mods> <target_decls>"
    IO.Process.exit 1
  initSearchPath (← findSysroot)
  let importMods := parseNames (args[0]!)
  let ifaceMods := parseNames (args[1]!)
  let targetDecls := parseNames (args[2]!)
  let mut imports : Array Import := #[]
  for m in importMods do
    imports := imports.push { module := m }
  let env ← importModules imports {} (trustLevel := 0)
  let ifaceIndices := ifaceMods.filterMap fun m => env.getModuleIdx? m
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


def _resolve_mathlib_lean_path() -> str:
    """Resolve and cache prebuilt Mathlib + dependency .olean directories via `lake env`."""
    global _CACHED_MATHLIB_PATH
    if _CACHED_MATHLIB_PATH is None:
        proc = subprocess.run(
            ['lake', 'env', sys.executable, '-c', 'import os; print(os.environ.get("LEAN_PATH", ""))'],
            cwd=ROOT,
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
    else:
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
) -> dict:
    """Create and sign a Level 2 portable auditor attestation for a small Lean interface."""
    _validate_module_names(statement_modules)
    if type(stub_module) is not str or not stub_module.startswith('NotaryPremise.') or not _MODULE_RE.fullmatch(stub_module):
        raise NotaryError(f'Invalid NotaryPremise stub module: {stub_module!r}')
    if not _HASH_RE.fullmatch(source_bundle_id) or not _HASH_RE.fullmatch(source_replay_digest):
        raise NotaryError('Source bundle and replay digests must use sha256:<64 hex>')
    decls = _validate_declarations(declarations)
    inv = inventory(interface_dir, interface_files)
    key = protected_key(auditor_key_path, provider=True)
    pub = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    fingerprint = hashlib.sha256(pub).hexdigest()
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
            'public_key': base64.b64encode(pub).decode('ascii'),
            'key_fingerprint': fingerprint,
        },
    }
    signature = base64.b64encode(key.sign(ATTESTATION_DOMAIN + canonical(core))).decode('ascii')
    return {
        'attestation_id': digest_core(core, 'attestation'),
        'core': core,
        'signature': signature,
    }


def _collect_actual_files(folder: Path) -> set[str]:
    return {
        p.relative_to(folder).as_posix()
        for p in folder.rglob('*')
        if p.is_file()
    }


def verify_attestation_envelope(
    att: dict,
    interface_dir: Path,
    trusted_auditors: set[str],
    policy_axioms: set[str],
    attested_store: dict[str, tuple[dict, Path]] | None = None,
    _visited: set[str] | None = None,
) -> dict[str, set[str]]:
    """Cryptographically and policy-verify an attestation and return authorized premises + trusted metadata."""
    visited = set() if _visited is None else set(_visited)
    if type(att) is not dict or set(att) != {'attestation_id', 'core', 'signature'}:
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
    if core['kernel_replayed'] is not True:
        raise NotaryError('Attestation missing Level 3 kernel replay flag')
    if att['attestation_id'] != digest_core(core, 'attestation'):
        raise NotaryError('Attestation digest mismatch')
    _validate_module_names(core['statement_modules'])
    stub_mod = core['stub_module']
    if type(stub_mod) is not str or not stub_mod.startswith('NotaryPremise.') or not _MODULE_RE.fullmatch(stub_mod):
        raise NotaryError('Malformed NotaryPremise stub module name')
    _validate_declarations(core['declarations'])

    # Axiom policy enforcement
    if not policy_axioms <= set(ALLOWED_STANDARD_AXIOMS):
        raise NotaryError('Consumer policy permits non-standard foundation axioms')
    att_axioms = core['allowed_axioms']
    if type(att_axioms) is not list or not set(att_axioms) <= policy_axioms:
        raise NotaryError('Attestation permits axioms outside consumer policy')

    # Auditor signature & key trust check
    auditor = core['auditor']
    if type(auditor) is not dict or set(auditor) != {
        'role',
        'display_name',
        'public_key',
        'key_fingerprint',
    }:
        raise NotaryError('Malformed auditor metadata')
    if auditor['role'] != 'trusted-auditor' or type(auditor['display_name']) is not str:
        raise NotaryError('Malformed auditor role or display name')
    pub_bytes = _decode_canonical_b64(auditor['public_key'], 'auditor public_key')
    sig_bytes = _decode_canonical_b64(att['signature'], 'attestation signature')
    fingerprint = hashlib.sha256(pub_bytes).hexdigest()
    if auditor['key_fingerprint'] != fingerprint:
        raise NotaryError('Auditor public_key fingerprint mismatch')
    if fingerprint not in trusted_auditors:
        raise NotaryError(f'Untrusted auditor key fingerprint: {fingerprint}')
    try:
        Ed25519PublicKey.from_public_bytes(pub_bytes).verify(
            sig_bytes, ATTESTATION_DOMAIN + canonical(core)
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
    authorized_premises = {d['premise_name'] for d in core['declarations']}
    store = attested_store or {}
    trans = core['transitive_premises']
    if type(trans) is not list:
        raise NotaryError('Malformed transitive_premises field')
    for dep in trans:
        if type(dep) is not dict or set(dep) != {'attestation_id', 'premise_name'}:
            raise NotaryError('Malformed transitive premise reference')
        dep_id = dep['attestation_id']
        if dep_id not in store:
            raise NotaryError(f'Missing transitive attestation for premise {dep["premise_name"]}')
        dep_att, dep_dir = store[dep_id]
        sub_auth = verify_attestation_envelope(
            dep_att, dep_dir, trusted_auditors, policy_axioms, store, visited
        )
        if dep['premise_name'] not in sub_auth['premises']:
            raise NotaryError(f'Transitive attestation {dep_id} does not export {dep["premise_name"]}')
        authorized_premises |= sub_auth['premises']
    return {'premises': authorized_premises}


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
        f'(auditor `{core["auditor"]["key_fingerprint"][:12]}`). -/',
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
        target = dest_src_root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(safe_path(src_dir, rel), target)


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
) -> dict:
    """Verify attestations, compile small interfaces + stubs + downstream with `--trust=0`, and audit axioms."""
    env_start = time.monotonic()
    binary, env = build_lean_env([work_dir / 'objects'], include_mathlib=include_mathlib)
    env_resolve_ms = round((time.monotonic() - env_start) * 1000)

    start = time.monotonic()
    src_root = work_dir / 'src'
    obj_root = work_dir / 'objects'
    src_root.mkdir(parents=True, exist_ok=True)
    obj_root.mkdir(parents=True, exist_ok=True)

    authorized_premises: set[str] = set()
    iface_modules: list[str] = []
    imported_modules: list[str] = []
    compile_plan: list[tuple[str, Path]] = []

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
            lean_file = src_root / (mod.replace('.', '/') + '.lean')
            if not lean_file.exists():
                raise NotaryError(f'Missing interface module file for {mod}')
            if all(m != mod for m, _ in compile_plan):
                compile_plan.append((mod, lean_file))

    for att, iface_dir in attestations:
        res = verify_attestation_envelope(
            att, iface_dir, trusted_auditors, policy_axioms, store
        )
        authorized_premises |= res['premises']
        _stage_transitive_interfaces(att, iface_dir)
        core = att['core']
        stub_mod = core['stub_module']
        stub_path = src_root / (stub_mod.replace('.', '/') + '.lean')
        stub_path.parent.mkdir(parents=True, exist_ok=True)
        stub_path.write_text(generate_premise_stub(att), encoding='utf-8')
        compile_plan.append((stub_mod, stub_path))
        imported_modules.append(stub_mod)

    downstream_inv_entries: list[dict] = []
    for mod, file_path, rel in downstream_modules:
        if not _MODULE_RE.fullmatch(mod):
            raise NotaryError(f'Invalid downstream module name: {mod!r}')
        dest = src_root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(file_path, dest)
        downstream_inv_entries.append({'path': rel, 'sha256': sha256(file_path)})
        compile_plan.append((mod, dest))
        imported_modules.append(mod)

    base_search_dirs = [
        Path(p)
        for p in env['LEAN_PATH'].split(os.pathsep)
        if p and Path(p).resolve() != obj_root.resolve()
    ]
    for mod, _ in compile_plan:
        rel_olean = Path(mod.replace('.', '/') + '.olean')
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

    compile_ms = round((time.monotonic() - compile_start) * 1000)
    audit_start = time.monotonic()
    audit_lean = work_dir / 'audit_axioms.lean'
    audit_lean.write_text(_AUDIT_LEAN_SOURCE, encoding='utf-8')
    audit_proc = subprocess.run(
        [
            str(binary),
            '--run',
            str(audit_lean),
            ','.join(imported_modules),
            ','.join(iface_modules),
            ','.join(target_declarations),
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

    # Verify small interface introduces zero custom axioms / sorryAx
    for decl_name, axs in audit_data['iface_axioms'].items():
        if not set(axs) <= policy_axioms:
            raise NotaryError(
                f'Small interface declaration {decl_name} introduces forbidden axiom(s): {axs}'
            )

    # Verify downstream targets only depend on policy_axioms union authorized_premises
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


def issue_attestation_receipt(
    *,
    attestations: list[tuple[dict, Path]],
    report: dict,
    policy_axioms: set[str],
    target_declarations: list[str],
    host_key_path: Path,
) -> dict:
    """Sign a local HMAC-SHA256 consumer receipt after a clean Level 2 admission."""
    key = protected_key(host_key_path, provider=False)
    state = {
        'schema': RECEIPT_SCHEMA,
        'profile': ATTESTATION_PROFILE,
        'toolchain': TOOLCHAIN,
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
    work_dir: Path,
    trusted_auditors: set[str],
    policy_axioms: set[str],
    host_key_path: Path,
    attested_store: dict[str, tuple[dict, Path]] | None = None,
) -> dict:
    """Fast local reuse check after confirming zero drift across attestations, interfaces, and outputs."""
    start = time.monotonic()
    key = protected_key(host_key_path, provider=False)
    state = receipt['state']
    expected_mac = hmac.new(key, RECEIPT_DOMAIN + canonical(state), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected_mac, receipt['mac']):
        raise NotaryError('Invalid attestation receipt MAC')
    if state['schema'] != RECEIPT_SCHEMA or state['toolchain'] != TOOLCHAIN:
        raise NotaryError('Receipt schema or toolchain mismatch')
    if set(state['policy_axioms']) != set(policy_axioms):
        raise NotaryError('Receipt policy axioms drifted')

    store = dict(attested_store or {})
    for att, iface_dir in attestations:
        store[att['attestation_id']] = (att, iface_dir)
    if state['attestation_ids'] != [att['attestation_id'] for att, _ in attestations]:
        raise NotaryError('Selected attestations changed since receipt issuance')

    authorized: set[str] = set()
    for att, iface_dir in attestations:
        authorized |= verify_attestation_envelope(
            att, iface_dir, trusted_auditors, policy_axioms, store
        )['premises']
    if state['authorized_premises'] != sorted(authorized):
        raise NotaryError('Authorized premise closure changed')

    current_downstream = sorted(
        ({'path': rel, 'sha256': sha256(p)} for p, rel in downstream_files),
        key=lambda x: x['path'],
    )
    if state['downstream_inventory'] != current_downstream:
        raise NotaryError('Downstream Lean source changed since receipt issuance')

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
