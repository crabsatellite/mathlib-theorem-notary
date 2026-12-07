# Theorem Notary

The Lean proof of Erdős Problem 848 establishes an upper bound that fits on one line. Its proof archive includes the certificates for the finite cases and contains 30,638 compiled modules, **30.03 GiB compressed**. How much of that archive should you need to prove a corollary in another project?

Theorem Notary lets you develop against a small, signed theorem interface and check your finished work against the original proof. Upstream, the Lean kernel checks the proof, and an auditor signs a record tying the exact statement file to the checked archive and its axiom list. Downstream, you verify that record and use the theorem as a named premise. Lean checks your new proof and shows the premise in `#print axioms`.

For Problem 848, a project with compatible prebuilt Mathlib needed just **11,433 bytes** for the statement file and signed record. At release, we linked the **same downstream Lean file** to the original theorem. Both corollaries compiled unchanged, and Lean reported only `propext`, `Classical.choice`, and `Quot.sound`. [Development check](Notary/erdos848-portable-result.json) · [Release check](Notary/erdos848-archive-result.json)

## Where to start

This repository is a fork of [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4). It retains the upstream library tree so the large Erdős 848 example can run against the pinned Mathlib revision. The Theorem Notary protocol and documentation are in [`Notary/`](Notary), and the runners are in [`scripts/`](scripts). The fork's base revision is recorded in the setup instructions below.

1. [Run the small three-project example](Notary/REFERENCE.md) to see one Lean project publish checked theorems and two downstream projects build on them. It uses the pinned Lean toolchain and does not need Mathlib or the Erdős 848 archive.
2. [Read the protocol and validation guide](Notary/VALIDATION.md) for the signed-interface and full-archive modes, including how the 848 example uses the same downstream source in both modes.
3. [Cite the paper and the exact implementation](CITATION.md). Alex Chengyu Li developed Theorem Notary. The [`notary-paper-v6`](https://github.com/crabsatellite/mathlib-theorem-notary/tree/notary-paper-v6) tag identifies the code for the paper's experiments.

For the motivating example, see [Reusing Lean theorems across repositories without downloading the proof archive](https://crabresearch.com/research/reuse-lean-theorems-across-repositories?lang=en).

## The Verification-Cost Problem

Today, Lean tools cover complementary pieces of single-project verification:
- **Lake** manages dependency versions, toolchains, and local/remote `.olean` build caches.
- **`Lean.Environment.replay` / `lean4checker`** replays compiled declarations through the Lean kernel without elaboration or tactic plugins.
- **Comparator** evaluates an untrusted `Solution` against a trusted `Challenge` file inside a `landrun` sandbox using `lean4export` and optional external kernels.

What breaks across independent project handoffs is **cross-project reuse cost**: downstream consumers either transfer and replay massive upstream `.olean` closures (for example, `30,638` modules / `30.03 GiB` compressed / `120.58 GiB` unpacked in a finite-certificate Erdős Problem 848 release), or drop provenance and replace upstream dependencies with raw unverified `axiom`s. Across a growing $n$-project chain ($m = n-1$ handoffs) with normalized local proof-replay costs $w_j \ge w_{\min} > 0$ and compact statement-interface admission costs $a_j \ll w_j$, repeated full-closure replay requires $\sum_{j=1}^k w_j$ at step $k$ ($O(k)$ when bounded) and $\sum_{k=1}^n \sum_{j=1}^k w_j \ge \frac{n(n+1)}{2} w_{\min} = \Omega(n^2)$ cumulatively, while bypassing replay with `sorry` or hand-copied `axiom`s propagates defects to all reachable downstream layers ($\sum_{k=j}^n w_k$ repair debt, $(1-\varepsilon)^m \to 0$ defect-free probability under per-handoff error rate $\varepsilon \in (0,1)$) before still requiring a full Comparator-style referee at integration time. Sealing isolated kernel replay once upstream turns an $N$-consumer fan-out cost $N w_1$ on an attested library into $w_1 + N a_1$ (and under an idealized modular increment check across $n$ layers, reduces cumulative work to $\sum_{k=1}^n w_k + \sum_{k=2}^n a_{k-1}$, linear in $n$ when $w_k, a_k$ are bounded; our prototype runs closed-bundle $O(|\text{closure}|)$ replay at seal/audit while daily small-interface imports re-elaborate transitive interfaces without ever transferring upstream proof bodies $w_j$).

Theorem Notary provides **one end-to-end Glass-Box workflow** across upstream publication and downstream reuse:
1. **Seal the full proof archive once upstream (`Notary/Verifier.lean`, `theorem-notary/lean-4.30-fresh/v1`)**: Independently replays the closed `.olean` bundle with extensions disabled, binding source bytes, declarations, axioms, and dependencies into a content-addressed archive; a host-keyed local HMAC receipt lets unchanged subsequent checks re-verify the local bundle in **`2.982 s`** instead of **`64.751 s`** (`21.7x` speedup on a three-package Lean 4.30 `Init`-only dependency chain).
2. **Import small attested interfaces downstream by default (`scripts/notary_attestation.py`, `theorem-notary/portable-attestation/v1`)**: Pairs a hybrid post-quantum (`ed25519+ml-dsa-65`) auditor signature (`32 B` Ed25519 + `1,952 B` ML-DSA-65 public key, `64 B` + `3,309 B` signature via OpenSSL 3.5+ `libcrypto`, with both signatures required) with a minimal `.lean` statement interface and its bound upstream digest (`source_bundle_id`). Consumer admission synthesizes controlled `NotaryPremise.<id>` stub axioms for the attested theorems, compiles newly elaborated files under `lean --trust=0`, and runs an embedded Lean checker (`audit_axioms.lean`) to verify permitted axioms and block any non-stub `NotaryPremise.*` declarations. On the `30,638`-module Erdős Problem 848 benchmark, the portable payload consists of `2,972 B` (`Erdos848/ProblemCore.lean`) + `8,461 B` (hybrid attestation) = **`11,433 B`**. First compilation and audit of new Mathlib corollaries takes **`78.405 s`** cold (`61.512 s` compile + `16.878 s` audit). Checking the unchanged HMAC receipt takes **`0.011 s`**.
3. **Audit full archives on demand**: Whenever a release gate or reviewer declines auditor-key delegation, they resolve the `source_bundle_id` digest recorded in the attestation to run full isolated `Verifier.lean` replay directly against the sealed archive.

Optional `provider-credit/v1` metadata tracks cryptographic origin attribution (`mathematical_endorsement: false`) separately from mathematical validity, as formalized in [Notary/Composition.lean](Notary/Composition.lean).

## Quick Verification Commands

Pin toolchain `leanprover/lean4:v4.30.0-rc2` (`elan`), install Python dependencies (`Notary/requirements.txt`), and ensure OpenSSL 3.5+ `libcrypto` is available for hybrid ML-DSA-65 signing/verification (discovered automatically from Git for Windows or overridden via `NOTARY_OPENSSL_LIBCRYPTO`). Note: this repository forks `mathlib4` at base commit `54e71fa9173471d591658f5380c46aaf050bbaae` on branch `notary/erdos848-v0`; in a clean clone, run `lake exe cache get` at base commit `54e71fa9173471d591658f5380c46aaf050bbaae` to fetch prebuilt `Mathlib` `.olean`s before checking out `notary/erdos848-v0` for the Erdős 848 downstream Mathlib check in `test_notary_attestation.py`. Then run:

```text
python scripts/test_notary_profile.py      # 20 tests: full-archive Verifier replay, local HMAC reuse, strict hostile fixtures
python scripts/test_notary_attestation.py  # Portable hybrid PQC small-interface benchmarks (3-project & Erdos 848) + 9 recorded hostile checks
python scripts/test_theorem_notary.py      # 16 tests: Ed25519 domain separation & immutable Erdos 848 archive adapter
```

## Documentation & Artifacts

- [Implementation & Architecture Guide](Notary/README.md)
- [Normative Strict Profile (`theorem-notary/lean-4.30-fresh/v1`)](Notary/SPEC.md)
- [Standalone Three-Project Reproduction (`Trees -> RoundTrip -> Payload`)](Notary/REFERENCE.md)
- [Validation Results & Hostile Security Fixtures](Notary/VALIDATION.md)
- [Comparison with Lake, `lean4checker`, Comparator, OpenTheory, and in-toto](Notary/RELATED_WORK.md)
- [Measured Benchmark Outputs: `reference-result.json`](Notary/reference-result.json) and [`attestation-result.json`](Notary/attestation-result.json)
- [Manuscript Source (`theorem_notary.tex`)](Notary/theorem_notary.tex) and [Zenodo Archive](https://doi.org/10.5281/zenodo.22658049)

The upstream `mathlib4` repository README follows below.

# Upstream mathlib4

![GitHub CI](https://github.com/leanprover-community/mathlib4/actions/workflows/build.yml/badge.svg?branch=master)
[![Bors enabled](https://raw.githubusercontent.com/bors-ng/bors-ng.github.io/refs/heads/master/images/badge_small.svg)](https://mathlib-bors-ca18eefec4cb.herokuapp.com/repositories/16)
[![project chat](https://img.shields.io/badge/zulip-join_chat-brightgreen.svg)](https://leanprover.zulipchat.com)
[![Gitpod Ready-to-Code](https://img.shields.io/badge/Gitpod-ready--to--code-blue?logo=gitpod)](https://gitpod.io/#https://github.com/leanprover-community/mathlib4)

[Mathlib](https://leanprover-community.github.io) is a user maintained library for the [Lean theorem prover](https://leanprover.github.io).
It contains both programming infrastructure and mathematics,
as well as tactics that use the former and allow to develop the latter.

## Installation

You can find detailed instructions to install Lean, mathlib, and supporting tools on [our website](https://leanprover-community.github.io/get_started.html).
Alternatively, click on one of the buttons below to open a GitHub Codespace or a Gitpod workspace containing the project.

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/leanprover-community/mathlib4)

[![Open in Gitpod](https://gitpod.io/button/open-in-gitpod.svg)](https://gitpod.io/#https://github.com/leanprover-community/mathlib4)

## Using `mathlib4` as a dependency

Please refer to
[https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency)

## Experimenting

Got everything installed? Why not start with the [tutorial project](https://leanprover-community.github.io/install/project.html)?

For more pointers, see [Learning Lean](https://leanprover-community.github.io/learn.html).

## Documentation

Besides the installation guides above and [Lean's general
documentation](https://docs.lean-lang.org/lean4/doc/), the documentation
of mathlib consists of:

- [The mathlib4 docs](https://leanprover-community.github.io/mathlib4_docs/index.html): documentation [generated
  automatically](https://github.com/leanprover/doc-gen4) from the source `.lean` files.
- A description of [currently covered theories](https://leanprover-community.github.io/theories.html),
  as well as an [overview](https://leanprover-community.github.io/mathlib-overview.html) for mathematicians.
- Some [extra Lean documentation](https://leanprover-community.github.io/learn.html) not specific to mathlib (see "Miscellaneous topics")
- Documentation for people who would like to [contribute to mathlib](https://leanprover-community.github.io/contribute/index.html)

Much of the discussion surrounding mathlib occurs in a [Zulip chat
room](https://leanprover.zulipchat.com/), and you are welcome to join, or read
along without signing up.  Questions from users at all levels of expertise are
welcome!  We also provide an [archive of the public
discussions](https://leanprover-community.github.io/archive/), which is useful
for quick reference.

## Contributing

The complete documentation for contributing to ``mathlib`` is located
[on the community guide contribute to mathlib](https://leanprover-community.github.io/contribute/index.html)

You may want to subscribe to the `mathlib4` channel on [Zulip](https://leanprover.zulipchat.com/) to introduce yourself and your plan to the community.
Often you can find community members willing to help you get started and advise you on the fit and
feasibility of your project.

* To obtain precompiled `olean` files, run `lake exe cache get`. (Skipping this step means the next step will be very slow.)
* To build `mathlib4` run `lake build`.
* To build and run all tests, run `lake test`.
* You can use `lake build Mathlib.Import.Path` to build a particular file, e.g. `lake build Mathlib.Algebra.Group.Defs`.
* If you added a new file, run the following command to update `Mathlib.lean`

  ```shell
  lake exe mk_all
  ```

### Guidelines

Mathlib has the following guidelines and conventions that must be followed

 - The [style guide](https://leanprover-community.github.io/contribute/style.html)
 - A guide on the [naming convention](https://leanprover-community.github.io/contribute/naming.html)
 - The [documentation style](https://leanprover-community.github.io/contribute/doc.html)

### Downloading cached build files

You can run `lake exe cache get` to download cached build files that are computed by `mathlib4`'s automated workflow.

If something goes mysteriously wrong,
you can try one of `lake clean` or `rm -rf .lake` before trying `lake exe cache get` again.
In some circumstances you might try `lake exe cache get!`
which re-downloads cached build files even if they are available locally.

Call `lake exe cache` to see its help menu.

### Building HTML documentation

The [mathlib4_docs repository](https://github.com/leanprover-community/mathlib4_docs)
is responsible for generating and publishing the
[mathlib4 docs](https://leanprover-community.github.io/mathlib4_docs/index.html).

That repo can be used to build the docs locally:
```shell
git clone https://github.com/leanprover-community/mathlib4_docs.git
cd mathlib4_docs
cp ../mathlib4/lean-toolchain .
lake exe cache get
lake build Mathlib:docs
```
The last step may take a while (>20 minutes).
The HTML files can then be found in `.lake/build/doc`.

## Transitioning from Lean 3

For users familiar with Lean 3 who want to get up to speed in Lean 4 and migrate their existing
Lean 3 code we have:

- A [survival guide](https://github.com/leanprover-community/mathlib4/wiki/Lean-4-survival-guide-for-Lean-3-users)
  for Lean 3 users
- [Instructions to run `mathport`](https://github.com/leanprover-community/mathport#running-on-a-project-other-than-mathlib)
  on a project other than mathlib. `mathport` is the tool the community used to port the entirety
  of `mathlib` from Lean 3 to Lean 4.

### Dependencies

If you are a mathlib contributor and want to update dependencies, use `lake update`,
or `lake update batteries aesop` (or similar) to update a subset of the dependencies.
This will update the `lake-manifest.json` file correctly.
You will need to make a PR after committing the changes to this file.

Please do not run `lake update -Kdoc=on` as previously advised, as the documentation related
dependencies should only be included when CI is building documentation.

## Maintainers:

For a list containing more detailed information, see https://leanprover-community.github.io/teams/maintainers.html

* Anne Baanen (@Vierkantor): algebra, number theory, tactics
* Matthew Robert Ballard (@mattrobball): algebra, algebraic geometry, category theory
* Riccardo Brasca (@riccardobrasca): algebra, number theory, algebraic geometry, category theory
* Kevin Buzzard (@kbuzzard): algebra, number theory, algebraic geometry, category theory
* Mario Carneiro (@digama0): lean formalization, tactics, type theory, proof engineering
* Bryan Gin-ge Chen (@bryangingechen): documentation, infrastructure
* Johan Commelin (@jcommelin): algebra, number theory, category theory, algebraic geometry
* Anatole Dedecker (@ADedecker): topology, functional analysis, calculus
* Rémy Degenne (@RemyDegenne): probability, measure theory, analysis
* Floris van Doorn (@fpvandoorn): measure theory, model theory, tactics
* Frédéric Dupuis (@dupuisf): linear algebra, functional analysis
* Sébastien Gouëzel (@sgouezel): topology, calculus, geometry, analysis, measure theory
* Markus Himmel (@TwoFX): category theory
* Yury G. Kudryashov (@urkud): analysis, topology, measure theory
* Robert Y. Lewis (@robertylewis): tactics, documentation
* Jireh Loreaux (@j-loreaux): analysis, topology, operator algebras
* Heather Macbeth (@hrmacbeth): geometry, analysis
* Patrick Massot (@patrickmassot): documentation, topology, geometry
* Bhavik Mehta (@b-mehta): category theory, combinatorics
* Kyle Miller (@kmill): combinatorics, tactics, metaprogramming
* Kim Morrison (@kim-em): category theory, tactics
* Oliver Nash (@ocfnash): algebra, geometry, topology
* Filippo A. E. Nuccio (@faenuccio): algebra, functional analysis, homology, number theory
* Joël Riou (@joelriou): category theory, homology, algebraic geometry
* Michael Rothgang (@grunweg): differential geometry, analysis, topology, linters
* Damiano Testa (@adomani): algebra, algebraic geometry, number theory, tactics, linters
* Adam Topaz (@adamtopaz): algebra, category theory, algebraic geometry
* Eric Wieser (@eric-wieser): algebra, infrastructure

## Past maintainers:

* Jeremy Avigad (@avigad): analysis
* Reid Barton (@rwbarton): category theory, topology
* Gabriel Ebner (@gebner): tactics, infrastructure, core, formal languages
* Johannes Hölzl (@johoelzl): measure theory, topology
* Simon Hudon (@cipher1024): tactics
* Chris Hughes (@ChrisHughes24): algebra
