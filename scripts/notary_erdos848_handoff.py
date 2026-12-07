"""Issue and audit the Erdős 848 handoff against its pinned kernel release."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from notary_attestation import (
    build_lean_env, compile_and_audit_downstream, issue_attestation_receipt,
    protected_auditor_key, sign_attestation, verify_attestation_envelope, verify_receipt_reuse,
)
from notary_fetch import safe_path, sha256
from theorem_notary import (
    AXIOMS, ENDPOINT, MODULE, REGISTRY, ROOT, STATEMENT, STORE, NotaryError,
    canonical, load, remote_evidence, validate_archive_descriptor, write,
)

INTERFACE = ROOT / 'Notary/Examples/Erdos848Interface'
CORE = 'Erdos848/ProblemCore.lean'
COROLLARIES = ROOT / 'Notary/Examples/Erdos848Corollaries.lean'
STUB_MODULE = 'NotaryPremise.Erdos848Stub'
PREMISE = 'NotaryPremise.erdos848_all_N'
SIGNATURE = '∀ N : ℕ, Erdos848.OriginalProblem848Statement N'
TARGETS = ['Erdos848Consumer.erdos848_upper_card_bound', 'Erdos848Consumer.erdos848_N25_at_most_one']
DOWNSTREAM = 'Erdos848Consumer.DownstreamCorollaries'


def archive_selection(component: dict) -> frozenset[tuple[str, str]]:
    """The consumer chooses the component and its recorded check independently."""
    return frozenset({(component['component_id'], 'sha256:' + component['core']['kernel_basis']['record_sha256'])})


def sign_archive_interface(folder: Path, key: Path, auditor_name: str = 'Upstream Mathlib Auditor') -> dict:
    component = load(REGISTRY)
    manifest = validate_archive_descriptor(component)
    record, record_hash = remote_evidence('proof-state.json')
    core = component['core']
    if (record_hash != core['kernel_basis']['record_sha256']
            or record['main_theorem'] != ENDPOINT or record['main_theorem_status'] != 'closed'
            or record['kernel_evidence']['mathematical_endpoint'] != ENDPOINT
            or record['main_statement'] != 'forall N, Erdos848.OriginalProblem848Statement N'
            or core['endpoint']['statement'] != STATEMENT):
        raise NotaryError('Archived all_N check or statement differs from the selected endpoint')
    original = next(row for row in manifest['files'] if row['source_path'] == 'lean4/' + CORE)
    pinned = [{'path': CORE, 'sha256': original['source_sha256']}]
    if sha256(safe_path(folder, CORE)) != original['source_sha256']:
        raise NotaryError('Interface differs from archived ProblemCore source')
    att = sign_attestation(
        interface_dir=folder, interface_files=[CORE], statement_modules=['Erdos848.ProblemCore'],
        declarations=[{'declaration': ENDPOINT, 'premise_name': PREMISE,
                       'signature': SIGNATURE, 'universe_params': []}],
        source_bundle_id=component['component_id'], source_replay_digest='sha256:' + record_hash,
        allowed_axioms=sorted(record['kernel_evidence']['mathematical_endpoint_axioms']),
        auditor_key_path=key, auditor_name=auditor_name, stub_module=STUB_MODULE,
        mathlib_commit=core['foundation']['mathlib_commit'], kernel_replayed=False,
    )
    if att['core']['interface_files'] != pinned:
        raise NotaryError('Signed interface inventory differs from the selected release')
    return att


def write_envelope(path: Path, attestation: dict) -> None:
    """Publish the exact canonical bytes counted in the transfer experiment."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(canonical(attestation))
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def portable_case() -> dict:
    component = load(REGISTRY)
    records = archive_selection(component)
    with tempfile.TemporaryDirectory(prefix='notary-848-') as temp:
        root = Path(temp)
        auditor_key = root / 'auditor.json'
        trust = {protected_auditor_key(auditor_key)['key_fingerprint']}
        envelope = root / 'received-attestation.json'
        write_envelope(envelope, sign_archive_interface(INTERFACE, auditor_key))
        iface = root / 'received-interface'
        (iface / CORE).parent.mkdir(parents=True)
        shutil.copyfile(INTERFACE / CORE, iface / CORE)
        att = load(envelope)
        policy = set(AXIOMS)
        # Existing consumers require fresh replay unless they select this exact historical record.
        for selection in (frozenset(), frozenset({(component['component_id'], 'sha256:' + '0' * 64)})):
            try:
                verify_attestation_envelope(att, iface, trust, policy, accepted_archive_records=selection)
            except NotaryError as error:
                if 'Historical kernel record' not in str(error):
                    raise
            else:
                raise AssertionError('Unselected archive record was accepted')
        common = dict(attestations=[(att, iface)], target_declarations=TARGETS, policy_axioms=policy)
        consumer = dict(trusted_auditors=trust, accepted_archive_records=records, work_dir=root / 'consume')
        rel = DOWNSTREAM.replace('.', '/') + '.lean'
        report = compile_and_audit_downstream(**common, **consumer,
            downstream_modules=[(DOWNSTREAM, COROLLARIES, rel)], include_mathlib=True)
        expected = sorted([*AXIOMS, PREMISE])
        if any(sorted(report['ledger'][name]) != expected for name in TARGETS):
            raise NotaryError('Portable corollary has an unexpected axiom ledger')
        host_key = root / 'host.key'
        receipt = issue_attestation_receipt(**common, report=report, host_key_path=host_key)
        warm = verify_receipt_reuse(**common, **consumer, receipt=receipt, host_key_path=host_key,
                                    downstream_files=[(COROLLARIES, rel)])
        if not warm['reused']:
            raise NotaryError('Matching receipt was not reused')
        return dict(component_id=component['component_id'], proof_state_sha256=att['core']['source_replay_digest'],
                    interface_sha256=att['core']['interface_files'][0]['sha256'],
                    corollaries_sha256=sha256(COROLLARIES), kernel_replayed_at_issuance=False,
                    archive_basis=component['core']['kernel_basis']['class'], interface_bytes=(iface / CORE).stat().st_size,
                    attestation_bytes=envelope.stat().st_size, archive_payload_bytes_required=0,
                    cold_ms=report['wall_ms'], env_resolve_ms=report['env_resolve_ms'],
                    compile_ms=report['compile_ms'], audit_ms=report['audit_ms'],
                    receipt_reuse_ms=warm['wall_ms'], ledger=report['ledger'])


def archive_case() -> dict:
    component = load(REGISTRY)
    manifest = validate_archive_descriptor(component)
    lib = STORE / 'erdos848/lib/lean'
    if not lib.is_dir() or (lib / '.notary-restore.lock').exists():
        raise NotaryError('Restore the pinned archive before checking the downstream audit')
    prefix = 'lean4/.lake/build/lib/lean/'
    files = {row['cache_path'].removeprefix(prefix): row for row in manifest['files']}
    if {p.relative_to(lib).as_posix() for p in lib.rglob('*') if p.is_file()} != set(files):
        raise NotaryError('Archive file inventory differs from the pinned release')
    for rel, row in files.items():
        if sha256(safe_path(lib, rel)) != row['cache_sha256']:
            raise NotaryError('Archive file differs from the pinned release: ' + rel)

    # Both environments compile the exact same corollary file. Only the imported adapter changes.
    binary, env = build_lean_env([lib], include_mathlib=True)
    with tempfile.TemporaryDirectory(prefix='notary-848-audit-') as temp:
        root = Path(temp)
        # No interface stub or Mathlib can shadow the selected archive in this run.
        env['LEAN_PATH'] = str(root) + os.pathsep + env['LEAN_PATH']
        stub = root / 'NotaryPremise/Erdos848Stub.lean'
        stub.parent.mkdir()
        stub.write_text(f'import {MODULE}\nnamespace NotaryPremise\n'
                        f'theorem erdos848_all_N : {SIGNATURE} := {ENDPOINT}\nend NotaryPremise\n',
                        encoding='utf8')
        args = [str(binary), '--trust=0', '-M32768', '--root=' + str(root)]
        def run(argv: list[str]) -> str:
            r = subprocess.run([*args, *argv], cwd=root, env=env, text=True,
                               encoding='utf8', errors='replace', capture_output=True)
            if r.returncode:
                raise NotaryError((r.stdout + r.stderr)[-4000:])
            return r.stdout
        run(['-o', str(stub.with_suffix('.olean')), str(stub)])
        local = root / (DOWNSTREAM.replace('.', '/') + '.lean')
        local.parent.mkdir()
        shutil.copyfile(COROLLARIES, local)
        log = run([str(local)])
    ledger = {}
    for n in TARGETS:
        match = re.search(re.escape("'" + n + "' depends on axioms:") + r'\s*\[([^]]+)\]', log)
        if not match or sorted(a.strip() for a in match[1].split(',')) != AXIOMS:
            raise NotaryError('Unexpected archive-backed axiom ledger: ' + n + '\n' + log)
        ledger[n] = sorted(a.strip() for a in match[1].split(','))
    return dict(component_id=component['component_id'], corollaries_sha256=sha256(COROLLARIES),
                upstream_basis=component['core']['kernel_basis']['class'], fresh_upstream_replay=False,
                archive_files_verified=len(files), endpoint=ENDPOINT, ledger=ledger)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='mode', required=True)
    commands.add_parser('portable', help='Exercise the small-interface consumer with a test auditor')
    commands.add_parser('archive', help='Link the same corollaries to the restored original theorem')
    issue = commands.add_parser('issue', help='Sign the pinned release record with your auditor key')
    issue.add_argument('--auditor-key', type=Path, required=True)
    issue.add_argument('--auditor-name', required=True)
    issue.add_argument('--output', type=Path, required=True)
    options = parser.parse_args()
    mode = options.mode
    if mode == 'issue':
        key = options.auditor_key.resolve()
        output = options.output.resolve()
        if key == output or key.is_relative_to(INTERFACE) or output.is_relative_to(INTERFACE):
            parser.error('Keep the signing key, output envelope, and statement interface separate.')
        attestation = sign_archive_interface(INTERFACE, key, options.auditor_name)
        write_envelope(output, attestation)
        print(attestation['attestation_id'])
        raise SystemExit(0)
    result = portable_case() if mode == 'portable' else archive_case()
    write(ROOT / 'Notary' / f'erdos848-{mode}-result.json', result)
    print('result_sha256=' + hashlib.sha256(canonical(result)).hexdigest())
    print('erdos848_' + mode + '=passed')
