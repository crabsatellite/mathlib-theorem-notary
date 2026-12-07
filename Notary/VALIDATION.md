# Validation and Observed Results

This repository validates both profiles against real Lean 4.30 kernel executions: isolated data-only kernel replay (`Verifier.lean` via `Lean.Environment.replay`) for full-archive bundles in [`reference-result.json`](reference-result.json), and `lean --trust=0` compilation plus embedded kernel-environment axiom auditing (`audit_axioms.lean`) for portable small-interface attestations in [`attestation-result.json`](attestation-result.json).

## 1. Full-Archive Replay & Local HMAC Bundle Reuse (`theorem-notary/lean-4.30-fresh/v1`)

Verified via `python scripts/test_notary_profile.py` (20 tests spanning 15 `attacks_rejected` checks in [`reference-result.json`](reference-result.json)), [reference runner](../scripts/notary_reference_experiment.py), [overlap probe](../scripts/notary_overlap_probe.py), and [dependency probe](../scripts/notary_dependency_probe.py). Note: fresh consumer admission on the three-package `Init`-only chain (`Trees -> RoundTrip -> Payload`, `64.751 s`) replays the full transitive `Init` stdlib closure (consistent with `63.276 s` `publisher.kernel_ms` out of `73.426 s` total in the publisher replay) instead of trusting prebuilt `Init` `.olean`s as cold `lake build` (`1.841 s`) does.

### Observed Timings (`Trees -> RoundTrip -> Payload`, [`reference-result.json`](reference-result.json))

| Operation | Workflow Stage / Mechanism | Elapsed (s) |
|---|---|---:|
| Fresh consumer admission (`Verifier.lean`) | Full-archive closure replay | 64.751 |
| Unchanged consumer acceptance reuse | Local HMAC bundle receipt | 2.982 |
| Changed dependency after explicit new lock | Full-archive closure replay | 69.548 |
| Content and provider credit checking alone | Metadata-only baseline (no kernel check) | 0.005 |
| Plain Lake build (fresh / warm) | Unverified build baseline | 1.841 / 0.921 |
| Notary-consuming Lake warm build | Local HMAC bundle receipt inside `lake build` | 7.101 |

### Full-Archive Hostile Fixtures

| Attacker-controlled change | Decisive check and observed result |
|---|---|
| Remove consumer theorem selection while keeping prior acceptance | `validate_lock` rejects missing typed nonempty selection. |
| Modify proof bytes, add undeclared module, or revise source under old lock | SHA-256 inventory and lock checks reject drift; `lake build` fails closed. |
| Sign an advertised `False` type with valid provider key under a new lock | Kernel type equality disagrees with declared interface and rejects (nested bundles included). |
| Conceal inner `sorry` module behind another module's valid proof of same name | Per-module original `ConstantInfo` comparison (`sameOriginal`) + `sorryAx` check reject. |
| Re-sign inner bundle omitting an actual dependency present only in outer package | Per-realization coverage (`check_realization_coverage`) rejects the inner omission. |
| Shadow `Lean.Replay` or `Init`, or include `@[init]` file-writing hook | Search-path check rejects before launch; `extensions_initialized = false` leaves the `@[init]` side-effect marker file uncreated. |
| Tamper saved consumer HMAC receipt | HMAC comparison fails authentication; cannot self-authorize from body fields. |

## 2. Portable Small-Interface Hybrid PQC Attestation (`theorem-notary/portable-attestation/v1`)

In portable small-interface mode, upstream auditors sign an `auditor-attestation/v1` envelope (distinct from origin-only `provider-credit/v1` envelopes) binding a small `.lean` interface such as `Erdos848/ProblemCore.lean` (`2,972 B`), while optional `attested_store` maps transitive upstream `attestation_id`s. Downstream consumers synthesize controlled `NotaryPremise.<id>` stubs, compile interfaces and corollaries under `lean --trust=0`, run `audit_axioms.lean` to enforce policy axioms and reject any non-stub `NotaryPremise.*` declarations (including test-injected custom axioms such as `sneak_sorry`), and cache subsequent unchanged builds via local HMAC `attestation-receipt/v1` receipts binding `target_declarations`, `signature_schemes`, and `objects/` `.olean` digests (`built_oleans`).

Verified via `python scripts/test_notary_attestation.py` against pinned `leanprover/lean4:v4.30.0-rc2` (`Mathlib` commit `54e71fa9173471d591658f5380c46aaf050bbaae`; OpenSSL 3.5+ `libcrypto` hybrid `ed25519+ml-dsa-65` signatures with `32 B` + `1,952 B` public keys, `64 B` + `3,309 B` signatures, and mandatory verification of both signatures; prebuilt local `Init` and `Mathlib` `.olean`s remain in the local TCB under `lean --trust=0`, and preventing elaboration-time side effects inside `interface_files` relies on Glass-Box inspection, auditor review, or OS sandboxing while `mathlib_commit` relies on consumer manifest pinning). All measurements recorded in [`attestation-result.json`](attestation-result.json).

### Multi-Hop `Init` Chain & Erdős Problem 848 Measurements

The three-package timings come from the hybrid-only [benchmark](attestation-result.json). The revised [848 portable run](erdos848-portable-result.json) uses the immutable release's actual kernel record. Archive and portable sizes below are serialized payloads; the consumer already has the pinned Lean/Mathlib base.

| Experiment | Metric / Scope | Measured Value |
|---|---|---:|
| `Trees -> RoundTrip` (cold) | Small-iface `lean --trust=0` + Lean axiom audit (`ed25519+ml-dsa-65`) | 11.639 s |
| `RoundTrip -> Payload` (cold / warm) | Small-iface `lean --trust=0` / local HMAC `attestation-receipt/v1` | 4.665 s / 0.021 s |
| Erdős 848 full archive (avoided) | `30,638` `.olean`s (`32,249,316,999` B zip / `129,476,102,424` B unpacked) | **0 B required by portable admission** |
| Erdős 848 portable package | `ProblemCore.lean` (`2,972` B) + hybrid attestation (`8,461` B) | **11,433 B** (`11.16 KiB`) |
| Erdős 848 cold downstream admission | Compile `ProblemCore` + stub + Mathlib corollaries (`61.512 s`) + `audit_axioms.lean` & `NotaryPremise` scan (`16.878 s`); separate pre-admission `lake env` lookup `2.003 s` | 78.405 s |
| Erdős 848 warm unchanged reuse | Local HMAC `attestation-receipt/v1` verification | 0.011 s |
| Erdős 848 audited axiom ledger | Both downstream corollaries (`erdos848_upper_card_bound`, `erdos848_N25_at_most_one`) | `[Classical.choice, NotaryPremise.erdos848_all_N, Quot.sound, propext]` |

In the pinned archive manifest, 652 files under source-path prefix `lean4/Erdos848/GeneratedFiveMillionPrefixTrace/` contribute 3,870,076,176 compiled bytes (3.60 GiB unpacked). This is one family of evidence for the finite colouring check.

The [archive audit](erdos848-archive-result.json) checks the same [corollary source](Examples/Erdos848Corollaries.lean) against the release endpoint. Both theorem ledgers contain precisely `Classical.choice`, `Quot.sound` and `propext`; the `NotaryPremise` dependency is discharged. The report records the common source hash and the number of verified archive modules.

### Portable-Attestation Hostile Checks

| Adversarial Manipulation | Decisive Check and Observed Rejection |
|---|---|
| Present `provider-credit/v1` envelope as auditor attestation | Schema / envelope check fails (`Unsupported attestation envelope fields`). |
| Sign attestation with valid rogue key outside `trusted_auditors` | Composite key fingerprint trust check fails (`Untrusted auditor key fingerprint`). |
| Declare `Lean.ofReduceBool` in `allowed_axioms` | Policy subset check fails (`Attestation permits axioms outside consumer policy`). |
| Modify `ProblemCore.lean` by appending a single comment | Strict SHA-256 inventory check fails (`Small interface SHA-256 inventory mismatch`). |
| Remove upstream auditor root while consuming multi-hop `RoundTrip` attestation | Recursive transitive verification fails (`Untrusted auditor key fingerprint`). |
| Inject custom `axiom sneak_sorry` directly inside small interface `.lean` | `audit_axioms.lean` fails (`Small interface declaration ... introduces forbidden axiom(s)`). |
| Downgrade attestation to classical `'ed25519'` | Rejected: portable attestations require both signatures. |
| Corrupt a single byte of the `ML-DSA-65` lattice signature | OpenSSL `EVP_DigestVerify` fails (`Invalid ML-DSA-65 signature`). |
| Corrupt a single byte of the companion `Ed25519` signature | Ed25519 verification fails (`Invalid auditor Ed25519 signature`). |

Additional adversarial regressions verified in `scripts/test_notary_attestation.py` exercise transitive `NotaryPremise` axiom forgery in non-stub downstream modules, `stdlib` (`Lean.Util.ForEachExpr`) shadowing rejection when `include_mathlib=True`, receipt tamper/drift/planted-artifact checks (`target_declarations`, `signature_schemes`, `built_oleans`, unexpected `objects/` files), transitive classical downgrade across `attested_store`, fail-closed `NOTARY_OPENSSL_LIBCRYPTO` overrides, and mismatched hybrid key self-tests.

## 3. Formal Composition Companion & Archive Adapter

- [`Composition.lean`](Composition.lean) proves inductive multi-hop soundness (`composition_sound`) and attribution separation (`credit_independent`, `replace_valid_credit`) with empty axiom dependencies.
- `python scripts/test_theorem_notary.py` (16 tests) exercises Ed25519 domain separation and the manifest-pinned archive binding in `erdos848.component.json`.
- Remaining future hardening includes cross-operator/cross-platform reproduction, sandboxed compilation for untrusted third-party sources before full-archive replay (such as `Comparator`/`landrun`), and direct `Lake` dependency integration.
