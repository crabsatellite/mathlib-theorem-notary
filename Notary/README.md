# Theorem Notary: Glass-Box Cross-Project Certificate Layer

Theorem Notary lets downstream Lean 4.30 projects reuse externally verified theorems without repeatedly re-downloading or re-replaying gigabyte `.olean` dependency closures, while keeping complete Level 3 proof artifacts permanently addressable for independent audit.

## Architecture Overview

| Mode | Artifact Profile | Upstream Payload Needed | Checking / Reuse Mechanism |
|---|---|---|---|
| **Level 3** (Strict Replay) | `theorem-notary/lean-4.30-fresh/v1` (`SPEC.md`) | Complete `.lean` + `.olean` closure | Data-only `Lean.Environment.replay` via `Verifier.lean` with extensions disabled |
| **Level 2a** (Local Reuse) | `theorem-notary/lean-4.30-fresh/v1` | Previously checked local bundle | Protected consumer HMAC receipt (`64.751 s` cold -> `2.982 s` warm on 3-proj chain) |
| **Level 2b** (Portable Small Interface) | `theorem-notary/portable-attestation/v1` | Small `.lean` statement interface + Ed25519 auditor attestation | `lean --trust=0` interface/downstream compile (local prebuilt `Init`/`Mathlib` `.olean`s remain in local TCB) + `audit_axioms.lean` ledger (`NotaryPremise.<id>`) + HMAC reuse |
| **Archive Adapter** | Legacy Release Binding (`theorem_notary.py`) | Local `30,638`-module manifest/cache | Opt-in Level 1 `grandfathered-kernel-archive` check (`fresh_local_replay: false`, verifies SHA-256 digests without fresh local replay) |

Optional `provider-credit/v1` blocks track key-attributed supply provenance (`"mathematical_endorsement": false`, separate cryptographic domain tag) independently of mathematical acceptance (`Composition.lean`).

## Key Repository Components

- [`SPEC.md`](SPEC.md): Normative wire and verification contract for `theorem-notary/lean-4.30-fresh/v1`.
- [`Verifier.lean`](Verifier.lean): Data-only Lean kernel replay checker with disabled extension initialization and per-realization coverage verification.
- [`Composition.lean`](Composition.lean): Formal Lean 4 proof of multi-hop inductive soundness (`composition_sound`) and attribution independence (`credit_independent`, `replace_valid_credit`).
- [`../scripts/notary_protocol.py`](../scripts/notary_protocol.py): Bundle verification, consumer locks, `Verifier.lean` orchestration, and Level 2a HMAC receipt reuse.
- [`../scripts/notary_attestation.py`](../scripts/notary_attestation.py): Level 2b portable auditor attestations (`auditor-attestation/v1`), policy-axiom interface checking (`lean --trust=0` + `Lean.Util.ForEachExpr` / `ConstantInfo` safety checks), `NotaryPremise` stub generation, transitive premise closure auditing, and warm `attestation-receipt/v1` reuse.
- [`../scripts/theorem_notary.py`](../scripts/theorem_notary.py): Manifest-pinned adapter for the `v1.0.5-kernel` Erdős Problem 848 release (`erdos848.component.json`).
- [`Examples/Erdos848Interface/Erdos848/ProblemCore.lean`](Examples/Erdos848Interface/Erdos848/ProblemCore.lean): Exact `2,972 B` upstream statement interface from `erdos-848-squarefree-product` commit `bb8e1b10`.
- [`reference-result.json`](reference-result.json) & [`attestation-result.json`](attestation-result.json): Executed benchmarks and hostile rejection logs.

## Running the Workflows

Ensure `leanprover/lean4:v4.30.0-rc2` is active via `elan` and Python dependencies are installed (`python -m pip install -r Notary/requirements.txt`). Note: precompiled Mathlib `.olean`s for the pinned base commit (`54e71fa9173471d591658f5380c46aaf050bbaae`) are required for the Erdős 848 downstream Mathlib check in `test_notary_attestation.py`.

### 1. Three-Project Strict Replay & Local Reuse (`Trees -> RoundTrip -> Payload`)

Runs full `Verifier.lean` replay (`64.751 s` cold), Level 2a local HMAC reuse (`2.982 s`), `lake build` integration, and all 15 strict-profile hostile rejection checks recorded in [`reference-result.json`](reference-result.json) (grouped into 7 attack categories in [`VALIDATION.md`](VALIDATION.md)):

```text
python scripts/test_notary_profile.py
```

For full manual standalone walkthrough steps, see [REFERENCE.md](REFERENCE.md).

### 2. Level 2b Portable Small-Interface Benchmarks & Security Tests

Exercises cross-project reuse without transferring heavy proof objects:
- **Multi-hop `Init` chain (`Trees -> RoundTrip -> Payload`)**: compiles small interfaces (`4.236 s`, `4.598 s` cold) and reuses warm HMAC receipts (`0.019 s`), tracking transitive `NotaryPremise` dependencies.
- **Erdős Problem 848 (`ProblemCore.lean` = `2,972 B` + attestation = `1,368 B`, `0 B` proof archive downloaded)**: avoids a `30.03 GiB` (`120.58 GiB` unpacked) `30,638`-module archive download while compiling newly elaborated Mathlib corollaries under `lean --trust=0` in `65.938 s` cold (`53.709 s` compile + `12.220 s` audit; separate pre-admission `lake env` path lookup `2.220 s`) and `0.011 s` warm (local prebuilt `Init`/`Mathlib` `.olean`s remain in local TCB).
- **Hostile rejections**: rejects wrong schema/domain (`provider-credit/v1`), untrusted auditor Ed25519 keys, broadened axiom policies (`Lean.ofReduceBool`), 1-byte tampered `ProblemCore.lean`, uncovered transitive premises, and inline interface `axiom` injections.

```text
python scripts/test_notary_attestation.py
```

### 3. Legacy Archive Adapter (`erdos848.component.json`)

For teams holding the full prechecked `v1.0.5-kernel` archive locally (`bb8e1b10`), inspect and test manifest-pinned archive binding:

```text
python scripts/theorem_notary.py show
python scripts/test_theorem_notary.py
```

## Integration Horizon with Lake and Comparator

In a Lean FRO / `mathlib` deployment, [Comparator](https://github.com/leanprover/comparator) can act as the Level 3 sandboxed auditor that produces a signed `auditor-attestation/v1` receipt tied to a trusted `Challenge`-style statement module (`ProblemCore.lean`), while Lake consumes small interfaces at Level 2b by default and resolves `source_bundle_id` to full `.olean` archives on demand for Level 3 release audits.
