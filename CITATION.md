# Citing Theorem Notary and mathlib

## Theorem Notary

To cite the protocol, use the paper by Alex Chengyu Li.

> Li, Alex Chengyu. 2026. *Theorem Notary: A Glass-Box Protocol for Reusing Kernel-Checked Theorems Across Lean Projects*. SSRN Scholarly Paper 7433979.

[SSRN paper](https://doi.org/10.2139/ssrn.7433979) · [Archived paper v6.0](https://doi.org/10.5281/zenodo.24934791)

```bibtex
@misc{li2026theoremnotary,
  author = {Li, Alex Chengyu},
  title  = {Theorem Notary: A Glass-Box Protocol for Reusing Kernel-Checked Theorems Across Lean Projects},
  year   = {2026},
  note   = {SSRN Scholarly Paper 7433979},
  doi    = {10.2139/ssrn.7433979},
  url    = {https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7433979}
}
```

For an implementation or benchmark reference, also include the code version you used. The paper v6.0 snapshot is [`notary-paper-v6`](https://github.com/crabsatellite/mathlib-theorem-notary/tree/notary-paper-v6), commit `7b648d4951306582faa56d36f4feea73831cc3f3`. The [standalone example](Notary/REFERENCE.md) and [validation guide](Notary/VALIDATION.md) describe the experiments and their scope.

## mathlib

Theorem Notary's reference repository is a fork of [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4).

If you use mathlib in your work, please cite:

> The mathlib Community. *The Lean Mathematical Library.* CPP 2020.
> https://doi.org/10.1145/3372885.3373824

### mathlib BibTeX

```bibtex
@inproceedings{mathlib2020,
  author    = {{The mathlib Community}},
  title     = {The {L}ean {M}athematical {L}ibrary},
  booktitle = {Proceedings of the 9th {ACM} {SIGPLAN} International Conference
               on Certified Programs and Proofs},
  series    = {CPP 2020},
  publisher = {ACM},
  address   = {New Orleans, LA, USA},
  year      = {2020},
  month     = jan,
  doi       = {10.1145/3372885.3373824},
  url       = {https://doi.org/10.1145/3372885.3373824}
}
```
