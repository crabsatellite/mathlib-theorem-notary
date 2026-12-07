# Contribution and Comparison with Existing Lean Tooling

The core problem addressed by Theorem Notary is **amortizing verification time and artifact transfer across independent Lean projects** without surrendering kernel accountability or formal provenance.

## Relation to Lean's Current Stack and Prior Systems

- **[Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)**: Provides pinned package manifests and content-cached `.olean` builds within a trusted dependency closure. Theorem Notary adds signed theorem-level interfaces, Level 3 data-only replay guarantees, and Level 2b small-interface imports that skip multi-gigabyte upstream build caches.
- **[`Lean.Environment.replay` / `lean4checker`](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/Lean/Replay.lean)**: Supplies the data-only kernel replay primitive over closed environments without tactic execution. Theorem Notary uses Lean's replay kernel inside `Verifier.lean`, adds consumer locks, multi-hop per-realization coverage (`check_realization_coverage`), HMAC local reuse (`64.751 s -> 2.982 s`), and cross-project small-interface attestations.
- **[Comparator](https://github.com/leanprover/comparator/tree/2312244ac716564a61cc0bf4e107d9abf1757a61)**: Judges an untrusted `Solution` module against a trusted `Challenge` module inside a `landrun` sandbox using `lean4export` (serialized kernel declarations) and optional external kernels (`nanoda`). Theorem Notary generalizes Comparator's trusted `Challenge` pattern into composable multi-project certificates (`auditor-attestation/v1` over small `.lean` statement interfaces) so a one-shot Comparator verification can be reused downstream (`4,340 B` vs `30.03 GiB` compressed on Erdős 848) while keeping the full Level 3 bundle addressable.
- **[OpenTheory](https://www.gilith.com/opentheory/)**: Exports and imports primitive kernel proof articles across HOL provers. Theorem Notary specializes to native Lean 4 interfaces, separating optional full-closure archive audit (Level 3) from fast downstream statement-interface consumption (Level 2b).
- **[in-toto](https://www.usenix.org/system/files/sec19-torres-arias.pdf)**: Cryptographically binds software build steps and supply provenance. Theorem Notary enforces an explicit separation (`Composition.lean`): supply attribution (`provider-credit/v1`, `"mathematical_endorsement": false`) records origin only, distinct from both Level 3 kernel replay and signed Level 2b auditor attestations (`auditor-attestation/v1`).

| System | Unit of Verification | Cross-Project Binding | Incremental Reuse | Upstream Transfer on Heavy Proofs |
|---|---|---|---|---|
| Lake | Package `.olean` tree | Pinned git / manifest | `.trace` input/dependency hash cache | Full `.olean` closure |
| `lean4checker` | Whole Lean environment | Workspace `.olean` closure | Whole-tree or `--fresh` module rerun | Full `.olean` closure |
| Comparator | Single `Solution` submission | Trusted `Challenge` file | Per-submission check | Challenge module + solution build |
| OpenTheory | Low-level HOL proof article | Theory package IDs | Article-level composition | Full low-level proof articles |
| **Theorem Notary** | Bundle & exported declaration | Signed `bundle_id` / iface SHA-256 | Level 2a / 2b HMAC reuse (`11 ms`–`3.0 s`) | `4,340 B` interface + attestation (`0 B` archive on #848) |

## Trust Boundaries vs. Adoption Path

Level 3 (`Verifier.lean`) requires zero delegation to an upstream auditor once local Lean/stdlib binaries are trusted. Level 2b (`portable-attestation/v1`) trades upstream consumer-side replay for trust in the designated auditor's Ed25519 signature, replay execution, and interface-to-bundle equivalence (with `auditor-attestation/v1` enforcing `toolchain` automatically and recording optional `mathlib_commit` for consumer manifest pinning), while relying locally on un-sandboxed `lean --trust=0` elaboration over `interface_files` (so elaboration-time side effects in `interface_files` rely on auditor review/Glass-Box inspection or OS sandboxing, and precompiled `Init`/pinned `Mathlib` `.olean`s on `LEAN_PATH` remain in local TCB) and `audit_axioms.lean` to keep every external assumption explicitly surfaced under `NotaryPremise` in Lean's own axiom ledger. A natural integration for Lean FRO / `mathlib` connects Comparator (producing `auditor-attestation/v1` receipts on CI passes) with Lake (consuming minimal `*Core.lean` interfaces by default and upgrading to Level 3 audit on demand).
