# Theorem Notary: Glass-Box Cross-Project Certificate Layer

Theorem Notary lets downstream Lean 4.30 projects reuse externally verified theorems without repeatedly re-downloading or re-replaying gigabyte `.olean` dependency closures, while keeping complete kernel-checkable proof archives permanently addressable for independent audit.

## End-to-End Workflow Overview

| Workflow Stage | Wire Profile | Upstream Payload Needed | Checking / Reuse Mechanism |
|---|---|---|---|
| **Archive Seal & On-Demand Audit** (upstream CI or release reviewer) | `theorem-notary/lean-4.30-fresh/v1` (`SPEC.md`) | Complete `.lean` + `.olean` closure | Data-only `Lean.Environment.replay` via `Verifier.lean` with extensions disabled |
| **Default Daily Import** (downstream development) | `theorem-notary/portable-attestation/v1` | Small `.lean` statement interface + hybrid `ed25519+ml-dsa-65` auditor attestation | Synthesize controlled `NotaryPremise.<id>` premise stubs, compile under `lean --trust=0` (local prebuilt `Init`/`Mathlib` `.olean`s remain in local TCB), and run embedded Lean checker `audit_axioms.lean` to audit reachable axioms and reject non-stub `NotaryPremise.*` declarations |
| **Warm Local Rebuild Cache** (either workflow above) | Host-local HMAC receipts (`bundle` or `attestation-receipt/v1`) | Previously verified local inputs & outputs | Bundle receipts hash `stdlib`, verifier/runner scripts, sources, and policy; `attestation-receipt/v1` binds the `toolchain` identifier, attestation IDs/schemes, interface/downstream sources, and built `objects/` `.olean` digests while re-checking attestation signatures on reuse |

Optional `provider-credit/v1` blocks track key-attributed supply provenance (`"mathematical_endorsement": false`, separate cryptographic domain tag) independently of mathematical acceptance (`Composition.lean`). For teams holding the pre-downloaded `30,638`-module Erdős Problem 848 `v1.0.5-kernel` release archive on disk, [`../scripts/theorem_notary.py`](../scripts/theorem_notary.py) also provides an opt-in offline SHA-256 manifest check (`--allow-grandfathered-archive`, `fresh_local_replay: false`).

## Key Repository Components

- [`SPEC.md`](SPEC.md): Normative wire and verification contract for `theorem-notary/lean-4.30-fresh/v1`.
- [`Verifier.lean`](Verifier.lean): Data-only Lean kernel replay checker with disabled extension initialization and per-realization coverage verification.
- [`Composition.lean`](Composition.lean): Formal Lean 4 proof of multi-hop inductive soundness (`composition_sound`) and attribution independence (`credit_independent`, `replace_valid_credit`).
- [`../scripts/notary_protocol.py`](../scripts/notary_protocol.py): Bundle verification, consumer locks, `Verifier.lean` orchestration, and local HMAC bundle receipt reuse.
- [`../scripts/notary_attestation.py`](../scripts/notary_attestation.py): Portable auditor attestations (`auditor-attestation/v1`) with required hybrid `ed25519+ml-dsa-65` signatures via OpenSSL 3.5+ `libcrypto`, composite key fingerprints, mandatory verification of both signatures, policy-axiom interface checking (`lean --trust=0` + `Lean.Util.ForEachExpr` / `ConstantInfo` safety & `NotaryPremise.*` ownership scans), controlled stub generation, and warm `attestation-receipt/v1` reuse.
- [`../scripts/theorem_notary.py`](../scripts/theorem_notary.py): Manifest-pinned adapter for the `v1.0.5-kernel` Erdős Problem 848 release (`erdos848.component.json`).
- [`Examples/Erdos848Interface/Erdos848/ProblemCore.lean`](Examples/Erdos848Interface/Erdos848/ProblemCore.lean): Exact `2,972 B` upstream statement interface from `erdos-848-squarefree-product` commit `bb8e1b10`.
- [`reference-result.json`](reference-result.json) & [`attestation-result.json`](attestation-result.json): Executed benchmarks and hostile rejection logs.

## Running the Workflows

Ensure `leanprover/lean4:v4.30.0-rc2` is active via `elan`, OpenSSL 3.5+ `libcrypto` (for ML-DSA-65 via `NOTARY_OPENSSL_LIBCRYPTO` or auto-detected Git for Windows `libcrypto-3-x64.dll`) is available, and Python dependencies are installed (`python -m pip install -r Notary/requirements.txt`). Note: precompiled Mathlib `.olean`s for the pinned base commit (`54e71fa9173471d591658f5380c46aaf050bbaae`) are required for the Erdős 848 downstream Mathlib check in `test_notary_attestation.py`.

### 1. Three-Project Full-Archive Replay & Local HMAC Reuse (`Trees -> RoundTrip -> Payload`, `Init`-only)

Runs full `Verifier.lean` replay (`64.751 s` cold), local HMAC bundle receipt reuse (`2.982 s`), `lake build` integration, and all 15 full-archive hostile rejection checks recorded in [`reference-result.json`](reference-result.json) (grouped into 7 attack categories in [`VALIDATION.md`](VALIDATION.md)):

```text
python scripts/test_notary_profile.py
```

For full manual standalone walkthrough steps, see [REFERENCE.md](REFERENCE.md).

### 2. Portable Small-Interface Hybrid PQC Benchmarks & Security Tests

For the revised #848 case, run `python scripts/notary_erdos848_handoff.py portable` from the repository root. To issue the portable envelope under your own auditor identity, run `python scripts/notary_erdos848_handoff.py issue --auditor-name NAME --auditor-key PRIVATE_KEY_PATH --output PUBLIC_ENVELOPE_PATH`. The issuer validates the pinned release record and the archived statement-source hash. The consumer explicitly selects the component and historical record. The archive audit checks the same corollary source against the original `all_N`. From the repository root, restore the immutable release if it is not already available: See [the common proof](Examples/Erdos848Corollaries.lean) and [portable results](erdos848-portable-result.json) and [archive results](erdos848-archive-result.json).

```text
python scripts/theorem_notary.py show
python scripts/notary_fetch.py --manifest .notary/ERDOS848_OLEAN_CACHE_MANIFEST.json --manifest-sha256 3cbde25db4c5eac8209dd428cc5d95eab648766023db87418c8ea8c66353c527 --base-url https://github.com/crabsatellite/erdos-848-squarefree-product/releases/download/v1.0.5-kernel --download-dir .notary/downloads --library-dir .notary/erdos848/lib/lean
python scripts/notary_erdos848_handoff.py archive
```

Exercises cross-project reuse without transferring heavy proof objects under hybrid `ed25519+ml-dsa-65` signatures:
- **Multi-hop `Init` chain (`Trees -> RoundTrip -> Payload`)**: compiles small interfaces (`11.639 s`, `4.665 s` cold) and reuses warm HMAC receipts (`0.021 s`), tracking transitive `NotaryPremise` dependencies.
- **Erdős Problem 848 (`ProblemCore.lean` = `2,972 B` + hybrid attestation = `8,461 B` = `11,433 B` total, `0 B` proof archive downloaded)**: avoids a `30.03 GiB` (`120.58 GiB` unpacked) `30,638`-module archive download while compiling newly elaborated Mathlib corollaries under `lean --trust=0` in `78.405 s` cold (`61.512 s` compile + `16.878 s` `NotaryPremise`-ownership & axiom audit; separate pre-admission `lake env` path lookup `2.003 s`) and `0.011 s` warm reuse (local prebuilt `Init`/`Mathlib` `.olean`s remain in local TCB).
- **Hostile & security regression checks**: records 9 hostile rejections in [`attestation-result.json`](attestation-result.json) covering wrong schema/domain (`provider-credit/v1`), untrusted auditor keys, broadened axiom policies (`Lean.ofReduceBool`), tampered `ProblemCore.lean`, uncovered transitive premises, inline interface `axiom` injections, single-signature downgrade attempts, corrupted ML-DSA-65 signatures, and corrupted Ed25519 signatures, plus additional regression checks for transitive axiom forgery, `stdlib` shadowing with Mathlib, receipt tampering/drift, `NOTARY_OPENSSL_LIBCRYPTO` fail-closed handling, and mismatched hybrid key self-tests.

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

In a Lean FRO / `mathlib` deployment, [Comparator](https://github.com/leanprover/comparator) acts as the sandboxed upstream auditor that produces a signed `auditor-attestation/v1` receipt tied to a trusted `Challenge`-style statement module (`ProblemCore.lean`), while Lake consumes small interfaces by default and resolves `source_bundle_id` to full `.olean` archives on demand for zero-delegation release audits.
