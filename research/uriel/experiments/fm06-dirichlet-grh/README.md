# FM-06 · Dirichlet GRH consequence closure

## The Finite Proof and the Open Premise

**Current paper, 171 pages.** [PDF](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.pdf) · [Editable TeX](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.tex) · [Reproducibility ZIP](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.zip) · [Zenodo](https://doi.org/10.5281/zenodo.24888042) · [alphaXiv](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

FM-06 studies how an explicit subgroup bound leads to a terminating, exact Lean implementation of Miller's test. The study replaced fifteen native-computation dependencies across 16,927 scheduled blocks. Stock Lean and verified con-ron accepted the finite certificates and the conditional Bach and Miller theorems with the three standard Lean axioms. Source-built con-ron accepted the discharged Bach and Miller bounds and matched their independent Mathlib specifications. The accepted Bach bound and the checked arithmetic implication give correctness for all natural inputs by modus ponens. Both replays of the earlier linked primality stream stopped at the local memory guard.

The paper follows the full argument from finite certificates and the analytic tail through the proof-export experiments, cutoff and paging measurements, theorem challenges, and subgroup-witness follow-ups. Alpöge's development and its community port supply the original nonvanishing proof. The LLS, Ankeny and Miller projects supply the reductions. Sutherland's verification record provides the replay benchmark. Cinna Davis supplied the repository lead.

| Topic | Where to read |
| --- | --- |
| Witness domain, exact pins and finite certificates for all fifteen fields | Chapters 1–4 and Appendix A |
| Provider proof dependencies and bounded Linux replays | Chapters 5–8 |
| Full exports, paging, and declaration-level memory trace | Chapters 9–11 |
| Exact cutoff transitions and the terminating Miller reference | Chapters 12–14 |
| Independent statements, the modular primality result, and the linked candidate | Chapters 15–16 |
| Sharp-coefficient analysis and Bach–Huelsbergen record comparison | Chapter 17 |

## Current verification work

Sernau's shorter readable proof supplies a second source for Dirichlet nonvanishing. The provider and consumer premise types match in Lean. A build under the shorter proof's Lean 4.35 and Mathlib pins is underway. The combined Bach, Miller, and primality export awaits its two checker verdicts. [Provider comparison](SHORT-GRH-ASSESSMENT.md)

The matched-compute experiment on certificate search remains prospective. [Protocol](records/baseline/protocols/W06_MATCHED_COMPUTE.md)

## Reproduce the results

Use the ZIP above for the paper's evidence and the exact files linked in each chapter. The repository also contains the authored Lean and Python code and the pinned source manifests. [Reproduction guide](reproduction/README.md) · [Track file checksums](SHA256SUMS)
