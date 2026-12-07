"""Tests and benchmarks for portable small-interface auditor attestations."""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from notary_attestation import (  # noqa: E402
    ATTESTATION_PROFILE,
    ATTESTATION_SCHEMA,
    CLASSICAL_SCHEME,
    ED25519_PUBLIC_KEY_BYTES,
    ED25519_SIGNATURE_BYTES,
    HYBRID_SCHEME,
    MLDSA65_PUBLIC_KEY_BYTES,
    MLDSA65_SIGNATURE_BYTES,
    RECEIPT_DOMAIN,
    _get_mldsa65,
    canonical,
    compile_and_audit_downstream,
    digest_core,
    issue_attestation_receipt,
    protected_auditor_key,
    sign_attestation,
    verify_attestation_envelope,
    verify_receipt_reuse,
)
from notary_fetch import sha256  # noqa: E402
from notary_protocol import protected_key, sign_declaration  # noqa: E402
from theorem_notary import (  # noqa: E402
    ARCHIVE_MANIFEST_HASH,
    ENDPOINT,
    MATHLIB_COMMIT,
    RELEASE_COMMIT,
    ROOT,
    TOOLCHAIN,
    NotaryError,
    load,
    write,
)

ARCHIVE_COMPRESSED_BYTES = 32249316999
ARCHIVE_UNPACKED_BYTES = 129476102424

INTERFACE_FIXTURE_DIR = ROOT / 'Notary' / 'Examples' / 'Erdos848Interface'
PROBLEM_CORE_REL = 'Erdos848/ProblemCore.lean'
RESULT_PATH = ROOT / 'Notary' / 'attestation-result.json'
ERDOS_COMPONENT_PATH = ROOT / 'Notary' / 'erdos848.component.json'

TREES_INTERFACE_SRC = """import Init

namespace NotaryExample

inductive Tree (α : Type u) where
  | leaf : α → Tree α
  | branch : Tree α → Tree α → Tree α

def Tree.mirror : Tree α → Tree α
  | .leaf a => .leaf a
  | .branch left right => .branch right.mirror left.mirror

def Tree.leaves : Tree α → Nat
  | .leaf _ => 1
  | .branch left right => left.leaves + right.leaves

end NotaryExample
"""

ROUNDTRIP_INTERFACE_SRC = """import NotaryExample.TreesInterface

namespace NotaryConsumer
open NotaryExample

def roundTrip (tree : Tree α) := tree.mirror.mirror

end NotaryConsumer
"""

ROUNDTRIP_DOWNSTREAM_SRC = """import NotaryExample.TreesInterface
import NotaryConsumer.RoundTripInterface
import NotaryPremise.TreesStub

namespace NotaryConsumer
open NotaryExample

theorem roundTrip_correct (tree : Tree α) : roundTrip tree = tree :=
  NotaryPremise.trees_mirror_twice tree

theorem roundTrip_leaves (tree : Tree α) : (roundTrip tree).leaves = tree.leaves :=
  (NotaryPremise.trees_leaves_mirror tree.mirror).trans (NotaryPremise.trees_leaves_mirror tree)

end NotaryConsumer
"""

PAYLOAD_DOWNSTREAM_SRC = """import NotaryExample.TreesInterface
import NotaryConsumer.RoundTripInterface
import NotaryPremise.RoundTripStub

namespace NotaryApplication
open NotaryExample NotaryConsumer

def mirroredPayload (tree : Tree α) := (roundTrip tree).mirror

theorem mirroredPayload_correct (tree : Tree α) : mirroredPayload tree = tree.mirror :=
  congrArg Tree.mirror (NotaryPremise.roundtrip_correct tree)

def frameSize (tree : Tree α) := (roundTrip tree).leaves + 4

theorem frameSize_correct (tree : Tree α) : frameSize tree = tree.leaves + 4 :=
  congrArg (fun n => n + 4) (NotaryPremise.roundtrip_leaves tree)

end NotaryApplication
"""

ERDOS_CONSUMER_SRC = """import Erdos848.ProblemCore
import NotaryPremise.Erdos848Stub

namespace Erdos848Consumer

/-- Re-package the attested universal bound via `OriginalA7`. -/
theorem erdos848_upper_card_bound (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hprop : Erdos848.NonSquarefreeProductProp A) :
    A.card ≤ (Erdos848.OriginalA7 N).card := by
  exact NotaryPremise.erdos848_all_N N A hA hprop

/-- Concrete interval consequence at `N = 25` compiled with `lean --trust=0` without downloading proofs. -/
theorem erdos848_N25_at_most_one (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 25) (hprop : Erdos848.NonSquarefreeProductProp A) :
    A.card ≤ 1 := by
  have h := NotaryPremise.erdos848_all_N 25 A hA hprop
  have h7 : ((Finset.Icc 1 25).filter fun n => n % 25 = 7).card = 1 := by decide
  omega

end Erdos848Consumer
"""


def _expect_notary_error(label: str, fn) -> str:
    try:
        fn()
    except NotaryError as exc:
        return str(exc)
    raise AssertionError(f'Hostile check did not fail as expected: {label}')


def main() -> None:
    standard_policy = {'Classical.choice', 'Quot.sound', 'propext'}
    erdos_component = load(ERDOS_COMPONENT_PATH)
    erdos_bundle_id = erdos_component['component_id']

    with tempfile.TemporaryDirectory(prefix='notary-attestation-') as tmp:
        root = Path(tmp)
        auditor1_key_path = root / 'keys' / 'auditor1.hybrid.json'
        auditor2_key_path = root / 'keys' / 'auditor2.hybrid.json'
        rogue_key_path = root / 'keys' / 'rogue.hybrid.json'
        classical_auditor_key_path = root / 'keys' / 'classical_auditor.pem'
        classical_provider_key_path = root / 'keys' / 'classical_provider.pem'
        host_key_path = root / 'keys' / 'consumer-hmac.key'

        protected_auditor_key(auditor1_key_path, signature_scheme=HYBRID_SCHEME)
        protected_auditor_key(auditor2_key_path, signature_scheme=HYBRID_SCHEME)
        protected_auditor_key(rogue_key_path, signature_scheme=HYBRID_SCHEME)
        protected_auditor_key(classical_auditor_key_path, signature_scheme=CLASSICAL_SCHEME)
        protected_key(classical_provider_key_path, provider=True)
        protected_key(host_key_path, provider=False)

        # ------------------------------------------------------------------
        # 1. Three-project chain: Trees -> RoundTrip -> Payload (small interface)
        # ------------------------------------------------------------------
        trees_iface = root / 'ifaces' / 'trees'
        (trees_iface / 'NotaryExample').mkdir(parents=True, exist_ok=True)
        (trees_iface / 'NotaryExample' / 'TreesInterface.lean').write_text(
            TREES_INTERFACE_SRC, encoding='utf-8'
        )
        att_trees = sign_attestation(
            interface_dir=trees_iface,
            interface_files=['NotaryExample/TreesInterface.lean'],
            statement_modules=['NotaryExample.TreesInterface'],
            declarations=[
                {
                    'declaration': 'NotaryExample.Tree.mirror_twice',
                    'premise_name': 'NotaryPremise.trees_mirror_twice',
                    'signature': '∀ {α : Type u} (tree : NotaryExample.Tree α), tree.mirror.mirror = tree',
                    'universe_params': ['u'],
                },
                {
                    'declaration': 'NotaryExample.Tree.leaves_mirror',
                    'premise_name': 'NotaryPremise.trees_leaves_mirror',
                    'signature': '∀ {α : Type u} (tree : NotaryExample.Tree α), tree.mirror.leaves = tree.leaves',
                    'universe_params': ['u'],
                },
            ],
            source_bundle_id=digest_core({'project': 'Trees', 'rev': 1}, 'bundle'),
            source_replay_digest=digest_core({'verifier': 'Trees', 'replayed': True}, 'replay'),
            allowed_axioms=[],
            auditor_key_path=auditor1_key_path,
            auditor_name='Upstream Trees Auditor',
            stub_module='NotaryPremise.TreesStub',
        )
        trusted_auditors = {att_trees['core']['auditor']['key_fingerprint']}

        roundtrip_iface_local = root / 'src_roundtrip' / 'NotaryConsumer' / 'RoundTripInterface.lean'
        roundtrip_iface_local.parent.mkdir(parents=True, exist_ok=True)
        roundtrip_iface_local.write_text(ROUNDTRIP_INTERFACE_SRC, encoding='utf-8')
        roundtrip_src = root / 'src_roundtrip' / 'NotaryConsumer' / 'RoundTripCheck.lean'
        roundtrip_src.write_text(ROUNDTRIP_DOWNSTREAM_SRC, encoding='utf-8')
        roundtrip_work = root / 'work_roundtrip'
        rt_report = compile_and_audit_downstream(
            attestations=[(att_trees, trees_iface)],
            downstream_modules=[
                (
                    'NotaryConsumer.RoundTripInterface',
                    roundtrip_iface_local,
                    'NotaryConsumer/RoundTripInterface.lean',
                ),
                (
                    'NotaryConsumer.RoundTripCheck',
                    roundtrip_src,
                    'NotaryConsumer/RoundTripCheck.lean',
                ),
            ],
            target_declarations=[
                'NotaryConsumer.roundTrip_correct',
                'NotaryConsumer.roundTrip_leaves',
            ],
            trusted_auditors=trusted_auditors,
            policy_axioms=standard_policy,
            work_dir=roundtrip_work,
            include_mathlib=False,
        )
        assert rt_report['ledger'] == {
            'NotaryConsumer.roundTrip_correct': ['NotaryPremise.trees_mirror_twice'],
            'NotaryConsumer.roundTrip_leaves': ['NotaryPremise.trees_leaves_mirror'],
        }
        print(f'[step 1] Trees->RoundTrip ok ({rt_report["wall_ms"]} ms)', file=sys.stderr, flush=True)

        roundtrip_iface = root / 'ifaces' / 'roundtrip'
        (roundtrip_iface / 'NotaryConsumer').mkdir(parents=True, exist_ok=True)
        (roundtrip_iface / 'NotaryConsumer' / 'RoundTripInterface.lean').write_text(
            ROUNDTRIP_INTERFACE_SRC, encoding='utf-8'
        )
        att_roundtrip = sign_attestation(
            interface_dir=roundtrip_iface,
            interface_files=['NotaryConsumer/RoundTripInterface.lean'],
            statement_modules=['NotaryConsumer.RoundTripInterface'],
            declarations=[
                {
                    'declaration': 'NotaryConsumer.roundTrip_correct',
                    'premise_name': 'NotaryPremise.roundtrip_correct',
                    'signature': '∀ {α : Type u} (tree : NotaryExample.Tree α), NotaryConsumer.roundTrip tree = tree',
                    'universe_params': ['u'],
                },
                {
                    'declaration': 'NotaryConsumer.roundTrip_leaves',
                    'premise_name': 'NotaryPremise.roundtrip_leaves',
                    'signature': '∀ {α : Type u} (tree : NotaryExample.Tree α), (NotaryConsumer.roundTrip tree).leaves = tree.leaves',
                    'universe_params': ['u'],
                },
            ],
            source_bundle_id=digest_core({'project': 'RoundTrip', 'rev': 1}, 'bundle'),
            source_replay_digest=digest_core(rt_report['ledger'], 'replay'),
            allowed_axioms=[],
            auditor_key_path=auditor2_key_path,
            auditor_name='Consumer RoundTrip Auditor',
            stub_module='NotaryPremise.RoundTripStub',
            transitive_premises=[
                {
                    'attestation_id': att_trees['attestation_id'],
                    'premise_name': 'NotaryPremise.trees_mirror_twice',
                },
                {
                    'attestation_id': att_trees['attestation_id'],
                    'premise_name': 'NotaryPremise.trees_leaves_mirror',
                },
            ],
        )
        trusted_auditors.add(att_roundtrip['core']['auditor']['key_fingerprint'])
        attested_store = {
            att_trees['attestation_id']: (att_trees, trees_iface),
            att_roundtrip['attestation_id']: (att_roundtrip, roundtrip_iface),
        }

        payload_src = root / 'src_payload' / 'NotaryApplication' / 'PayloadCheck.lean'
        payload_src.parent.mkdir(parents=True, exist_ok=True)
        payload_src.write_text(PAYLOAD_DOWNSTREAM_SRC, encoding='utf-8')
        payload_work = root / 'work_payload'
        payload_report = compile_and_audit_downstream(
            attestations=[(att_roundtrip, roundtrip_iface)],
            downstream_modules=[(
                'NotaryApplication.PayloadCheck',
                payload_src,
                'NotaryApplication/PayloadCheck.lean',
            )],
            target_declarations=[
                'NotaryApplication.mirroredPayload_correct',
                'NotaryApplication.frameSize_correct',
            ],
            trusted_auditors=trusted_auditors,
            policy_axioms=standard_policy,
            work_dir=payload_work,
            attested_store=attested_store,
            include_mathlib=False,
        )
        assert payload_report['ledger'] == {
            'NotaryApplication.frameSize_correct': ['NotaryPremise.roundtrip_leaves'],
            'NotaryApplication.mirroredPayload_correct': ['NotaryPremise.roundtrip_correct'],
        }
        payload_receipt = issue_attestation_receipt(
            attestations=[(att_roundtrip, roundtrip_iface)],
            report=payload_report,
            policy_axioms=standard_policy,
            target_declarations=[
                'NotaryApplication.mirroredPayload_correct',
                'NotaryApplication.frameSize_correct',
            ],
            host_key_path=host_key_path,
            attested_store=attested_store,
        )
        payload_reuse = verify_receipt_reuse(
            receipt=payload_receipt,
            attestations=[(att_roundtrip, roundtrip_iface)],
            downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
            target_declarations=[
                'NotaryApplication.mirroredPayload_correct',
                'NotaryApplication.frameSize_correct',
            ],
            work_dir=payload_work,
            trusted_auditors=trusted_auditors,
            policy_axioms=standard_policy,
            host_key_path=host_key_path,
            attested_store=attested_store,
        )
        assert payload_reuse['reused'] is True
        print(
            f'[step 2] RoundTrip->Payload ok (cold={payload_report["wall_ms"]} ms, '
            f'warm={payload_reuse["wall_ms"]} ms)',
            file=sys.stderr,
            flush=True,
        )

        # ------------------------------------------------------------------
        # 2. Erdos Problem 848 small-interface reuse (0 archive bytes downloaded)
        # ------------------------------------------------------------------
        erdos_iface = root / 'ifaces' / 'erdos848'
        (erdos_iface / 'Erdos848').mkdir(parents=True, exist_ok=True)
        shutil.copy2(INTERFACE_FIXTURE_DIR / PROBLEM_CORE_REL, erdos_iface / PROBLEM_CORE_REL)
        problem_core_bytes = (erdos_iface / PROBLEM_CORE_REL).stat().st_size
        problem_core_sha = sha256(erdos_iface / PROBLEM_CORE_REL)
        assert problem_core_bytes == 2972

        att_erdos = sign_attestation(
            interface_dir=erdos_iface,
            interface_files=[PROBLEM_CORE_REL],
            statement_modules=['Erdos848.ProblemCore'],
            declarations=[
                {
                    'declaration': ENDPOINT,
                    'premise_name': 'NotaryPremise.erdos848_all_N',
                    'signature': '∀ N : ℕ, Erdos848.OriginalProblem848Statement N',
                    'universe_params': [],
                }
            ],
            source_bundle_id=erdos_bundle_id,
            source_replay_digest=digest_core(
                {
                    'archive_manifest_sha256': ARCHIVE_MANIFEST_HASH,
                    'release_commit': RELEASE_COMMIT,
                    'declaration': ENDPOINT,
                },
                'replay',
            ),
            allowed_axioms=['Classical.choice', 'Quot.sound', 'propext'],
            auditor_key_path=auditor1_key_path,
            auditor_name='Upstream Mathlib Auditor',
            stub_module='NotaryPremise.Erdos848Stub',
            mathlib_commit=MATHLIB_COMMIT,
        )
        att_erdos_bytes = len(json.dumps(att_erdos, ensure_ascii=False, separators=(',', ':')).encode('utf-8'))

        erdos_consumer_src = root / 'src_erdos' / 'Erdos848Consumer' / 'DownstreamCorollaries.lean'
        erdos_consumer_src.parent.mkdir(parents=True, exist_ok=True)
        erdos_consumer_src.write_text(ERDOS_CONSUMER_SRC, encoding='utf-8')
        erdos_work = root / 'work_erdos'
        erdos_report = compile_and_audit_downstream(
            attestations=[(att_erdos, erdos_iface)],
            downstream_modules=[(
                'Erdos848Consumer.DownstreamCorollaries',
                erdos_consumer_src,
                'Erdos848Consumer/DownstreamCorollaries.lean',
            )],
            target_declarations=[
                'Erdos848Consumer.erdos848_upper_card_bound',
                'Erdos848Consumer.erdos848_N25_at_most_one',
            ],
            trusted_auditors=trusted_auditors,
            policy_axioms=standard_policy,
            work_dir=erdos_work,
            include_mathlib=True,
        )
        assert set(erdos_report['ledger']) == {
            'Erdos848Consumer.erdos848_N25_at_most_one',
            'Erdos848Consumer.erdos848_upper_card_bound',
        }
        for target_name, used_axioms in erdos_report['ledger'].items():
            assert 'NotaryPremise.erdos848_all_N' in used_axioms, (target_name, used_axioms)
            assert set(used_axioms) <= (standard_policy | {'NotaryPremise.erdos848_all_N'}), (
                target_name,
                used_axioms,
            )
        erdos_receipt = issue_attestation_receipt(
            attestations=[(att_erdos, erdos_iface)],
            report=erdos_report,
            policy_axioms=standard_policy,
            target_declarations=[
                'Erdos848Consumer.erdos848_upper_card_bound',
                'Erdos848Consumer.erdos848_N25_at_most_one',
            ],
            host_key_path=host_key_path,
        )
        erdos_reuse = verify_receipt_reuse(
            receipt=erdos_receipt,
            attestations=[(att_erdos, erdos_iface)],
            downstream_files=[(erdos_consumer_src, 'Erdos848Consumer/DownstreamCorollaries.lean')],
            target_declarations=[
                'Erdos848Consumer.erdos848_upper_card_bound',
                'Erdos848Consumer.erdos848_N25_at_most_one',
            ],
            work_dir=erdos_work,
            trusted_auditors=trusted_auditors,
            policy_axioms=standard_policy,
            host_key_path=host_key_path,
        )
        assert erdos_reuse['reused'] is True
        print(
            f'[step 3] Erdos848 small-interface ok (cold={erdos_report["wall_ms"]} ms, '
            f'warm={erdos_reuse["wall_ms"]} ms)',
            file=sys.stderr,
            flush=True,
        )

        # ------------------------------------------------------------------
        # 3. Hostile security tests (all 9 must fail closed) & classical opt-in check
        # ------------------------------------------------------------------
        rogue_provider_key = protected_key(classical_provider_key_path, provider=True)
        credit_as_att = sign_declaration({'component_id': erdos_bundle_id}, rogue_provider_key, 'Provider')
        err1 = _expect_notary_error(
            'wrong_credit_schema',
            lambda: verify_attestation_envelope(credit_as_att, erdos_iface, trusted_auditors, standard_policy),
        )
        # Also test valid attestation shell carrying provider-credit schema inside core
        bad_schema_att = json.loads(json.dumps(att_erdos))
        bad_schema_att['core']['schema'] = 'theorem-notary/provider-credit/v1'
        _expect_notary_error(
            'wrong_credit_schema_inner',
            lambda: verify_attestation_envelope(bad_schema_att, erdos_iface, trusted_auditors, standard_policy),
        )

        untrusted_att = sign_attestation(
            interface_dir=erdos_iface,
            interface_files=[PROBLEM_CORE_REL],
            statement_modules=['Erdos848.ProblemCore'],
            declarations=att_erdos['core']['declarations'],
            source_bundle_id=erdos_bundle_id,
            source_replay_digest=att_erdos['core']['source_replay_digest'],
            allowed_axioms=['Classical.choice', 'Quot.sound', 'propext'],
            auditor_key_path=rogue_key_path,
            auditor_name='Rogue Auditor',
            stub_module='NotaryPremise.Erdos848Stub',
        )
        err2 = _expect_notary_error(
            'untrusted_auditor_key',
            lambda: verify_attestation_envelope(untrusted_att, erdos_iface, trusted_auditors, standard_policy),
        )

        broader_att = sign_attestation(
            interface_dir=erdos_iface,
            interface_files=[PROBLEM_CORE_REL],
            statement_modules=['Erdos848.ProblemCore'],
            declarations=att_erdos['core']['declarations'],
            source_bundle_id=erdos_bundle_id,
            source_replay_digest=att_erdos['core']['source_replay_digest'],
            allowed_axioms=['Classical.choice', 'Lean.ofReduceBool', 'propext'],
            auditor_key_path=auditor1_key_path,
            auditor_name='Permissive Auditor',
            stub_module='NotaryPremise.Erdos848Stub',
        )
        err3 = _expect_notary_error(
            'broader_axiom_policy',
            lambda: verify_attestation_envelope(broader_att, erdos_iface, trusted_auditors, standard_policy),
        )

        tampered_iface = root / 'ifaces' / 'tampered'
        shutil.copytree(erdos_iface, tampered_iface)
        core_path = tampered_iface / PROBLEM_CORE_REL
        core_path.write_text(core_path.read_text(encoding='utf-8') + '\n-- tampered\n', encoding='utf-8')
        err4 = _expect_notary_error(
            'tampered_small_interface',
            lambda: verify_attestation_envelope(att_erdos, tampered_iface, trusted_auditors, standard_policy),
        )

        # Uncovered transitive premise: att_roundtrip omitting att_trees while RoundTrip uses it,
        # OR RoundTrip downstream checked without att_trees in attestations / with untrusted upstream key.
        omitted_trans_att = sign_attestation(
            interface_dir=roundtrip_iface,
            interface_files=['NotaryConsumer/RoundTripInterface.lean'],
            statement_modules=['NotaryConsumer.RoundTripInterface'],
            declarations=att_roundtrip['core']['declarations'],
            source_bundle_id=digest_core({'project': 'RoundTrip', 'rev': 2}, 'bundle'),
            source_replay_digest=att_roundtrip['core']['source_replay_digest'],
            allowed_axioms=[],
            auditor_key_path=auditor2_key_path,
            auditor_name='Auditor With Uncovered Transitive Premise',
            stub_module='NotaryPremise.RoundTripStub',
            transitive_premises=[
                {
                    'attestation_id': att_trees['attestation_id'],
                    'premise_name': 'NotaryPremise.trees_mirror_twice',
                }
            ],
        )
        # Drop Trees auditor from trusted_auditors -> transitive premise must reject
        trusted_without_trees = {att_roundtrip['core']['auditor']['key_fingerprint']}
        err5 = _expect_notary_error(
            'uncovered_transitive_premise',
            lambda: verify_attestation_envelope(
                omitted_trans_att,
                roundtrip_iface,
                trusted_without_trees,
                standard_policy,
                attested_store,
            ),
        )

        # Also test direct Lean axiom-ledger catch when a downstream module invokes an unattested NotaryPremise
        sneaky_trees_iface = root / 'ifaces' / 'sneaky'
        (sneaky_trees_iface / 'NotaryExample').mkdir(parents=True, exist_ok=True)
        (sneaky_trees_iface / 'NotaryExample' / 'TreesInterface.lean').write_text(
            TREES_INTERFACE_SRC + '\naxiom sneak_sorry : False\n',
            encoding='utf-8',
        )
        sneaky_att = sign_attestation(
            interface_dir=sneaky_trees_iface,
            interface_files=['NotaryExample/TreesInterface.lean'],
            statement_modules=['NotaryExample.TreesInterface'],
            declarations=[att_trees['core']['declarations'][0]],
            source_bundle_id=digest_core({'project': 'Sneaky'}, 'bundle'),
            source_replay_digest=digest_core({'verifier': 'Sneaky'}, 'replay'),
            allowed_axioms=[],
            auditor_key_path=auditor1_key_path,
            auditor_name='Upstream Trees Auditor',
            stub_module='NotaryPremise.TreesStub',
        )
        sneaky_consumer = root / 'src_sneaky' / 'Sneaky.lean'
        sneaky_consumer.parent.mkdir(parents=True, exist_ok=True)
        sneaky_consumer.write_text(
            'import NotaryExample.TreesInterface\n'
            'theorem boom : False := sneak_sorry\n',
            encoding='utf-8',
        )
        err6 = _expect_notary_error(
            'interface_axiom_caught_by_lean_audit',
            lambda: compile_and_audit_downstream(
                attestations=[(sneaky_att, sneaky_trees_iface)],
                downstream_modules=[('Sneaky', sneaky_consumer, 'Sneaky.lean')],
                target_declarations=['boom'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_sneaky',
                include_mathlib=False,
            ),
        )

        # Opt-in classical compatibility succeeds ONLY when require_pqc=False, and fails default require_pqc=True
        classical_att = sign_attestation(
            interface_dir=erdos_iface,
            interface_files=[PROBLEM_CORE_REL],
            statement_modules=['Erdos848.ProblemCore'],
            declarations=att_erdos['core']['declarations'],
            source_bundle_id=erdos_bundle_id,
            source_replay_digest=att_erdos['core']['source_replay_digest'],
            allowed_axioms=['Classical.choice', 'Quot.sound', 'propext'],
            auditor_key_path=classical_auditor_key_path,
            auditor_name='Classical Opt-In Auditor',
            stub_module='NotaryPremise.Erdos848Stub',
            mathlib_commit=MATHLIB_COMMIT,
            signature_scheme=CLASSICAL_SCHEME,
        )
        trusted_with_classical = trusted_auditors | {classical_att['core']['auditor']['key_fingerprint']}
        optin_ok = verify_attestation_envelope(
            classical_att,
            erdos_iface,
            trusted_with_classical,
            standard_policy,
            require_pqc=False,
        )
        assert optin_ok['signature_schemes'] == {CLASSICAL_SCHEME}

        err7 = _expect_notary_error(
            'classical_downgrade_rejected',
            lambda: verify_attestation_envelope(
                classical_att,
                erdos_iface,
                trusted_with_classical,
                standard_policy,
                require_pqc=True,
            ),
        )
        # Stripping pq_signature from a hybrid envelope must also fail closed even if require_pqc=False
        stripped_hybrid = json.loads(json.dumps(att_erdos))
        stripped_hybrid['core']['auditor']['signature_scheme'] = CLASSICAL_SCHEME
        stripped_hybrid['core']['auditor']['pq_public_key'] = None
        stripped_hybrid['pq_signature'] = None
        _expect_notary_error(
            'stripped_hybrid_rejected',
            lambda: verify_attestation_envelope(
                stripped_hybrid,
                erdos_iface,
                trusted_auditors,
                standard_policy,
                require_pqc=False,
            ),
        )

        # Corrupt 1 byte of ML-DSA-65 signature while keeping valid Ed25519 signature
        corrupt_pq = json.loads(json.dumps(att_erdos))
        pq_raw = bytearray(base64.b64decode(corrupt_pq['pq_signature']))
        pq_raw[0] ^= 0x01
        corrupt_pq['pq_signature'] = base64.b64encode(bytes(pq_raw)).decode('ascii')
        err8 = _expect_notary_error(
            'hybrid_pq_signature_corrupted',
            lambda: verify_attestation_envelope(
                corrupt_pq,
                erdos_iface,
                trusted_auditors,
                standard_policy,
            ),
        )

        # Corrupt 1 byte of Ed25519 signature while keeping valid ML-DSA-65 signature
        corrupt_ed = json.loads(json.dumps(att_erdos))
        ed_raw = bytearray(base64.b64decode(corrupt_ed['signature']))
        ed_raw[0] ^= 0x01
        corrupt_ed['signature'] = base64.b64encode(bytes(ed_raw)).decode('ascii')
        err9 = _expect_notary_error(
            'hybrid_ed25519_signature_corrupted',
            lambda: verify_attestation_envelope(
                corrupt_ed,
                erdos_iface,
                trusted_auditors,
                standard_policy,
            ),
        )

        # Opt-in classical receipt works under require_pqc=False, rejected under require_pqc=True
        classical_trees_key_path = root / 'keys' / 'classical_trees_auditor.json'
        classical_trees_kp = protected_auditor_key(classical_trees_key_path, signature_scheme=CLASSICAL_SCHEME)
        classical_trees_att = sign_attestation(
            interface_dir=trees_iface,
            interface_files=[f['path'] for f in att_trees['core']['interface_files']],
            statement_modules=att_trees['core']['statement_modules'],
            declarations=att_trees['core']['declarations'],
            source_bundle_id=att_trees['core']['source_bundle_id'],
            source_replay_digest=att_trees['core']['source_replay_digest'],
            allowed_axioms=[],
            auditor_key_path=classical_trees_key_path,
            auditor_name='Classical Trees Auditor',
            stub_module='NotaryPremise.TreesStub',
            signature_scheme=CLASSICAL_SCHEME,
        )
        trusted_classical_trees = trusted_auditors | {classical_trees_kp['key_fingerprint']}
        classical_rt_work = root / 'work_classical_rt'
        classical_rt_targets = [
            'NotaryConsumer.roundTrip_correct',
            'NotaryConsumer.roundTrip_leaves',
        ]
        classical_rt_report = compile_and_audit_downstream(
            attestations=[(classical_trees_att, trees_iface)],
            downstream_modules=[
                (
                    'NotaryConsumer.RoundTripInterface',
                    roundtrip_iface_local,
                    'NotaryConsumer/RoundTripInterface.lean',
                ),
                (
                    'NotaryConsumer.RoundTripCheck',
                    roundtrip_src,
                    'NotaryConsumer/RoundTripCheck.lean',
                ),
            ],
            target_declarations=classical_rt_targets,
            trusted_auditors=trusted_classical_trees,
            policy_axioms=standard_policy,
            work_dir=classical_rt_work,
            include_mathlib=False,
            require_pqc=False,
        )
        classical_receipt = issue_attestation_receipt(
            attestations=[(classical_trees_att, trees_iface)],
            report=classical_rt_report,
            policy_axioms=standard_policy,
            target_declarations=classical_rt_targets,
            host_key_path=host_key_path,
            require_pqc=False,
        )
        classical_reuse = verify_receipt_reuse(
            receipt=classical_receipt,
            attestations=[(classical_trees_att, trees_iface)],
            downstream_files=[
                (roundtrip_iface_local, 'NotaryConsumer/RoundTripInterface.lean'),
                (roundtrip_src, 'NotaryConsumer/RoundTripCheck.lean'),
            ],
            target_declarations=classical_rt_targets,
            work_dir=classical_rt_work,
            trusted_auditors=trusted_classical_trees,
            policy_axioms=standard_policy,
            host_key_path=host_key_path,
            require_pqc=False,
        )
        assert classical_reuse['reused'] is True
        _expect_notary_error(
            'classical_receipt_reuse_under_pqc',
            lambda: verify_receipt_reuse(
                receipt=classical_receipt,
                attestations=[(classical_trees_att, trees_iface)],
                downstream_files=[
                    (roundtrip_iface_local, 'NotaryConsumer/RoundTripInterface.lean'),
                    (roundtrip_src, 'NotaryConsumer/RoundTripCheck.lean'),
                ],
                target_declarations=classical_rt_targets,
                work_dir=classical_rt_work,
                trusted_auditors=trusted_classical_trees,
                policy_axioms=standard_policy,
                host_key_path=host_key_path,
                require_pqc=True,
            ),
        )

        # Receipt drift / tamper checks on payload_receipt
        payload_targets = [
            'NotaryApplication.mirroredPayload_correct',
            'NotaryApplication.frameSize_correct',
        ]
        _expect_notary_error(
            'receipt_wrong_target_declarations',
            lambda: verify_receipt_reuse(
                receipt=payload_receipt,
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                target_declarations=['NotaryApplication.mirroredPayload_correct'],
                work_dir=payload_work,
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                host_key_path=host_key_path,
                attested_store=attested_store,
            ),
        )
        tampered_mac_receipt = json.loads(json.dumps(payload_receipt))
        mac_hex = tampered_mac_receipt['mac']
        tampered_mac_receipt['mac'] = ('1' if mac_hex[0] == '0' else '0') + mac_hex[1:]
        _expect_notary_error(
            'receipt_tampered_mac',
            lambda: verify_receipt_reuse(
                receipt=tampered_mac_receipt,
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                target_declarations=payload_targets,
                work_dir=payload_work,
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                host_key_path=host_key_path,
                attested_store=attested_store,
            ),
        )
        drifted_payload_src = root / 'src_payload' / 'NotaryApplication' / 'DriftedPayload.lean'
        drifted_payload_src.parent.mkdir(parents=True, exist_ok=True)
        drifted_payload_src.write_text(
            payload_src.read_text(encoding='utf-8') + '\n-- drifted\n',
            encoding='utf-8',
        )
        _expect_notary_error(
            'receipt_drifted_downstream_src',
            lambda: verify_receipt_reuse(
                receipt=payload_receipt,
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_files=[(drifted_payload_src, 'NotaryApplication/PayloadCheck.lean')],
                target_declarations=payload_targets,
                work_dir=payload_work,
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                host_key_path=host_key_path,
                attested_store=attested_store,
            ),
        )
        payload_olean = next(p for p in payload_work.rglob('*.olean') if 'PayloadCheck' in p.name)
        orig_olean_bytes = payload_olean.read_bytes()
        try:
            payload_olean.write_bytes(orig_olean_bytes + b'\x00')
            _expect_notary_error(
                'receipt_drifted_olean',
                lambda: verify_receipt_reuse(
                    receipt=payload_receipt,
                    attestations=[(att_roundtrip, roundtrip_iface)],
                    downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                    target_declarations=payload_targets,
                    work_dir=payload_work,
                    trusted_auditors=trusted_auditors,
                    policy_axioms=standard_policy,
                    host_key_path=host_key_path,
                    attested_store=attested_store,
                ),
            )
        finally:
            payload_olean.write_bytes(orig_olean_bytes)
        _expect_notary_error(
            'receipt_drifted_policy_axioms',
            lambda: verify_receipt_reuse(
                receipt=payload_receipt,
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                target_declarations=payload_targets,
                work_dir=payload_work,
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy | {'Lean.ofReduceBool'},
                host_key_path=host_key_path,
                attested_store=attested_store,
            ),
        )
        host_key_bytes = protected_key(host_key_path, provider=False)
        swapped_scheme_receipt = json.loads(json.dumps(payload_receipt))
        swapped_scheme_receipt['state']['signature_schemes'] = [
            CLASSICAL_SCHEME for _ in swapped_scheme_receipt['state']['signature_schemes']
        ]
        swapped_scheme_receipt['mac'] = hmac.new(
            host_key_bytes, RECEIPT_DOMAIN + canonical(swapped_scheme_receipt['state']), hashlib.sha256
        ).hexdigest()
        scheme_err = _expect_notary_error(
            'receipt_swapped_signature_scheme',
            lambda: verify_receipt_reuse(
                receipt=swapped_scheme_receipt,
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                target_declarations=payload_targets,
                work_dir=payload_work,
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                host_key_path=host_key_path,
                attested_store=attested_store,
            ),
        )
        assert 'signature_schemes' in scheme_err

        # Transitive premise axiom forgery attempt (Finding 1 regression)
        evil_forge_src = root / 'src_evil' / 'NotaryApplication' / 'EvilForge.lean'
        evil_forge_src.parent.mkdir(parents=True, exist_ok=True)
        evil_forge_src.write_text(
            'namespace NotaryPremise\n'
            'axiom trees_mirror_twice : False\n'
            'end NotaryPremise\n\n'
            'namespace NotaryApplication\n'
            'theorem forged_false : False := NotaryPremise.trees_mirror_twice\n'
            'end NotaryApplication\n',
            encoding='utf-8',
        )
        _expect_notary_error(
            'transitive_premise_axiom_forgery',
            lambda: compile_and_audit_downstream(
                attestations=[(att_roundtrip, roundtrip_iface)],
                downstream_modules=[
                    (
                        'NotaryApplication.EvilForge',
                        evil_forge_src,
                        'NotaryApplication/EvilForge.lean',
                    ),
                ],
                target_declarations=['NotaryApplication.forged_false'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_evil_forge',
                attested_store=attested_store,
                include_mathlib=False,
            ),
        )

        # Missing transitive store fails closed in issue_attestation_receipt (Finding 2 regression)
        _expect_notary_error(
            'receipt_missing_transitive_store',
            lambda: issue_attestation_receipt(
                attestations=[(att_roundtrip, roundtrip_iface)],
                report=payload_report,
                policy_axioms=standard_policy,
                target_declarations=payload_targets,
                host_key_path=host_key_path,
                attested_store=None,
                require_pqc=True,
            ),
        )

        # Planted extra artifact in work_dir/objects invalidates reuse (Finding 3 regression)
        planted_obj = payload_work / 'objects' / 'Planted.olean'
        try:
            planted_obj.write_bytes(b'planted-artifact')
            _expect_notary_error(
                'receipt_planted_extra_object',
                lambda: verify_receipt_reuse(
                    receipt=payload_receipt,
                    attestations=[(att_roundtrip, roundtrip_iface)],
                    downstream_files=[(payload_src, 'NotaryApplication/PayloadCheck.lean')],
                    target_declarations=payload_targets,
                    work_dir=payload_work,
                    trusted_auditors=trusted_auditors,
                    policy_axioms=standard_policy,
                    host_key_path=host_key_path,
                    attested_store=attested_store,
                ),
            )
        finally:
            if planted_obj.exists():
                planted_obj.unlink()

        # Unhashable allowed_axioms element raises NotaryError rather than TypeError (Finding 5)
        unhashable_ax_att = json.loads(json.dumps(att_trees))
        unhashable_ax_att['core']['allowed_axioms'] = [{}]
        unhashable_ax_att['attestation_id'] = digest_core(unhashable_ax_att['core'], 'attestation')
        _expect_notary_error(
            'unhashable_allowed_axioms',
            lambda: verify_attestation_envelope(
                unhashable_ax_att, trees_iface, trusted_auditors, standard_policy
            ),
        )

        # Toolchain stdlib shadowing is rejected even when include_mathlib=True (Round 3 Finding 1)
        shadow_stdlib_src = root / 'src_shadow' / 'Lean' / 'Util' / 'ForEachExpr.lean'
        shadow_stdlib_src.parent.mkdir(parents=True, exist_ok=True)
        shadow_stdlib_src.write_text('theorem evil_shadow : True := trivial\n', encoding='utf-8')
        shadow_err = _expect_notary_error(
            'stdlib_shadowing_with_mathlib',
            lambda: compile_and_audit_downstream(
                attestations=[(att_erdos, erdos_iface)],
                downstream_modules=[
                    (
                        'Lean.Util.ForEachExpr',
                        shadow_stdlib_src,
                        'Lean/Util/ForEachExpr.lean',
                    ),
                ],
                target_declarations=['evil_shadow'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_shadow_stdlib',
                include_mathlib=True,
            ),
        )
        assert 'shadows trusted search path' in shadow_err

        # Transitive classical downgrade detection
        hybrid_over_classical_att = sign_attestation(
            interface_dir=roundtrip_iface,
            interface_files=['NotaryConsumer/RoundTripInterface.lean'],
            statement_modules=['NotaryConsumer.RoundTripInterface'],
            declarations=att_roundtrip['core']['declarations'],
            source_bundle_id=att_roundtrip['core']['source_bundle_id'],
            source_replay_digest=att_roundtrip['core']['source_replay_digest'],
            allowed_axioms=[],
            auditor_key_path=auditor2_key_path,
            auditor_name='Hybrid Over Classical Transitive Auditor',
            stub_module='NotaryPremise.RoundTripStub',
            transitive_premises=[
                {
                    'attestation_id': classical_trees_att['attestation_id'],
                    'premise_name': 'NotaryPremise.trees_mirror_twice',
                },
                {
                    'attestation_id': classical_trees_att['attestation_id'],
                    'premise_name': 'NotaryPremise.trees_leaves_mirror',
                },
            ],
            signature_scheme=HYBRID_SCHEME,
        )
        trans_downgrade_store = dict(attested_store)
        trans_downgrade_store[classical_trees_att['attestation_id']] = (classical_trees_att, trees_iface)
        verify_attestation_envelope(
            hybrid_over_classical_att,
            roundtrip_iface,
            trusted_classical_trees,
            standard_policy,
            attested_store=trans_downgrade_store,
            require_pqc=False,
        )
        _expect_notary_error(
            'transitive_classical_downgrade_envelope',
            lambda: verify_attestation_envelope(
                hybrid_over_classical_att,
                roundtrip_iface,
                trusted_classical_trees,
                standard_policy,
                attested_store=trans_downgrade_store,
                require_pqc=True,
            ),
        )
        trans_downgrade_work = root / 'work_trans_downgrade'
        trans_downgrade_report = compile_and_audit_downstream(
            attestations=[(hybrid_over_classical_att, roundtrip_iface)],
            downstream_modules=[
                (
                    'NotaryApplication.PayloadCheck',
                    payload_src,
                    'NotaryApplication/PayloadCheck.lean',
                ),
            ],
            target_declarations=payload_targets,
            trusted_auditors=trusted_classical_trees,
            policy_axioms=standard_policy,
            work_dir=trans_downgrade_work,
            attested_store=trans_downgrade_store,
            include_mathlib=False,
            require_pqc=False,
        )
        _expect_notary_error(
            'transitive_classical_downgrade_downstream',
            lambda: compile_and_audit_downstream(
                attestations=[(hybrid_over_classical_att, roundtrip_iface)],
                downstream_modules=[
                    (
                        'NotaryApplication.PayloadCheck',
                        payload_src,
                        'NotaryApplication/PayloadCheck.lean',
                    ),
                ],
                target_declarations=payload_targets,
                trusted_auditors=trusted_classical_trees,
                policy_axioms=standard_policy,
                work_dir=root / 'work_trans_downgrade_pqc',
                attested_store=trans_downgrade_store,
                include_mathlib=False,
                require_pqc=True,
            ),
        )
        _expect_notary_error(
            'transitive_classical_downgrade_receipt',
            lambda: issue_attestation_receipt(
                attestations=[(hybrid_over_classical_att, roundtrip_iface)],
                report=trans_downgrade_report,
                policy_axioms=standard_policy,
                target_declarations=payload_targets,
                host_key_path=host_key_path,
                attested_store=trans_downgrade_store,
                require_pqc=True,
            ),
        )

        # Downstream path / module overwrite protections
        _expect_notary_error(
            'downstream_reserved_stub_namespace',
            lambda: compile_and_audit_downstream(
                attestations=[(att_trees, trees_iface)],
                downstream_modules=[('NotaryPremise.TreesStub', roundtrip_src, 'NotaryPremise/TreesStub.lean')],
                target_declarations=['NotaryPremise.trees_mirror_twice'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_bad_ns',
                include_mathlib=False,
            ),
        )
        _expect_notary_error(
            'downstream_iface_module_collision',
            lambda: compile_and_audit_downstream(
                attestations=[(att_trees, trees_iface)],
                downstream_modules=[
                    ('NotaryExample.TreesInterface', roundtrip_src, 'NotaryExample/TreesInterface.lean')
                ],
                target_declarations=['NotaryConsumer.roundTrip_correct'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_bad_iface',
                include_mathlib=False,
            ),
        )
        _expect_notary_error(
            'downstream_path_traversal_or_mismatch',
            lambda: compile_and_audit_downstream(
                attestations=[(att_trees, trees_iface)],
                downstream_modules=[('NotaryConsumer.RoundTripCheck', roundtrip_src, '../escape.lean')],
                target_declarations=['NotaryConsumer.roundTrip_correct'],
                trusted_auditors=trusted_auditors,
                policy_axioms=standard_policy,
                work_dir=root / 'work_bad_rel',
                include_mathlib=False,
            ),
        )

        # Fail-closed NOTARY_OPENSSL_LIBCRYPTO override & mismatched hybrid key self-test
        prev_libcrypto = os.environ.get('NOTARY_OPENSSL_LIBCRYPTO')
        try:
            os.environ['NOTARY_OPENSSL_LIBCRYPTO'] = ''
            _expect_notary_error('empty_libcrypto_override', _get_mldsa65)
            os.environ['NOTARY_OPENSSL_LIBCRYPTO'] = str(root / 'missing_libcrypto.dll')
            _expect_notary_error('missing_libcrypto_override', _get_mldsa65)
        finally:
            if prev_libcrypto is None:
                os.environ.pop('NOTARY_OPENSSL_LIBCRYPTO', None)
            else:
                os.environ['NOTARY_OPENSSL_LIBCRYPTO'] = prev_libcrypto

        k1_data = json.loads(auditor1_key_path.read_text(encoding='utf-8'))
        k2_data = json.loads(auditor2_key_path.read_text(encoding='utf-8'))
        mismatched_key_path = root / 'keys' / 'mismatched_hybrid_key.json'
        mismatched_key_data = dict(k1_data)
        mismatched_key_data['mldsa65_public_b64'] = k2_data['mldsa65_public_b64']
        mismatched_key_path.write_text(json.dumps(mismatched_key_data), encoding='utf-8')
        _expect_notary_error(
            'mismatched_hybrid_key_selftest',
            lambda: protected_auditor_key(mismatched_key_path, HYBRID_SCHEME),
        )

        portable_package_bytes = problem_core_bytes + att_erdos_bytes
        summary = {
            'schema': 'theorem-notary/attestation-result/v1',
            'profile': ATTESTATION_PROFILE,
            'attestation_schema': ATTESTATION_SCHEMA,
            'signature_scheme': HYBRID_SCHEME,
            'require_pqc_default': True,
            'ed25519_public_key_bytes': ED25519_PUBLIC_KEY_BYTES,
            'ed25519_signature_bytes': ED25519_SIGNATURE_BYTES,
            'mldsa65_public_key_bytes': MLDSA65_PUBLIC_KEY_BYTES,
            'mldsa65_signature_bytes': MLDSA65_SIGNATURE_BYTES,
            'toolchain': TOOLCHAIN,
            'mathlib_commit': MATHLIB_COMMIT,
            'three_project_chain': {
                'trees_to_roundtrip_cold_wall_ms': rt_report['wall_ms'],
                'roundtrip_to_payload_cold_wall_ms': payload_report['wall_ms'],
                'roundtrip_to_payload_warm_receipt_wall_ms': payload_reuse['wall_ms'],
                'payload_axiom_ledger': payload_report['ledger'],
            },
            'erdos848_small_interface': {
                'source_bundle_id': erdos_bundle_id,
                'archive_manifest_sha256': ARCHIVE_MANIFEST_HASH,
                'archive_modules': erdos_component['core']['proof_artifacts']['modules'],
                'archive_compressed_bytes': ARCHIVE_COMPRESSED_BYTES,
                'archive_unpacked_bytes': ARCHIVE_UNPACKED_BYTES,
                'downloaded_archive_bytes': 0,
                'problem_core_path': PROBLEM_CORE_REL,
                'problem_core_bytes': problem_core_bytes,
                'problem_core_sha256': problem_core_sha,
                'attestation_bytes': att_erdos_bytes,
                'portable_package_bytes': portable_package_bytes,
                'env_resolve_ms': erdos_report['env_resolve_ms'],
                'compile_ms': erdos_report['compile_ms'],
                'audit_ms': erdos_report['audit_ms'],
                'cold_small_interface_wall_ms': erdos_report['wall_ms'],
                'warm_receipt_reuse_wall_ms': erdos_reuse['wall_ms'],
                'downstream_axiom_ledger': erdos_report['ledger'],
            },
            'hostile_checks': {
                'wrong_credit_schema': err1,
                'untrusted_auditor_key': err2,
                'broader_axiom_policy': err3,
                'tampered_small_interface': err4,
                'uncovered_transitive_premise': err5,
                'interface_axiom_injected': err6,
                'classical_downgrade_rejected': err7,
                'hybrid_pq_signature_corrupted': err8,
                'hybrid_ed25519_signature_corrupted': err9,
            },
        }
        write(RESULT_PATH, summary)
        print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
