# FM-06 · Dirichlet GRH consequence closure

## The Finite Proof and the Open Premise

**Current paper · v5, 174 pages.** [174-page PDF](https://github.com/nousentllc/riemann-hypothesis/blob/d1301e54df026f4c510b647f05ef928383a49da5/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v5.pdf) · [Editable TeX](https://github.com/nousentllc/riemann-hypothesis/blob/d1301e54df026f4c510b647f05ef928383a49da5/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v5.tex) · [Reproducibility ZIP](https://github.com/nousentllc/riemann-hypothesis/blob/d1301e54df026f4c510b647f05ef928383a49da5/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v5.zip) · [Proof-route diagram](https://github.com/nousentllc/riemann-hypothesis/blob/d1301e54df026f4c510b647f05ef928383a49da5/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/FM06-Proof-Routes-v5.pdf)

FM-06 studies how an explicit subgroup bound leads to a terminating, exact Lean implementation of Miller’s test. The study replaced fifteen native-computation dependencies across 16,927 scheduled blocks. Both checkers accepted the combined export of the discharged Bach and Miller bounds and the all-input primality theorem.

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

The completed joint replay uses Sernau’s shorter readable proof for the nonvanishing premise. The [canonical FM-06 record](https://github.com/nousentllc/riemann-hypothesis/blob/experiments/fm06-dirichlet-grh-public/research/uriel/experiments/fm06-dirichlet-grh/README.md) tracks the current paper and verification result. [Code and checker receipts](https://github.com/nousentllc/riemann-hypothesis/blob/d1301e54df026f4c510b647f05ef928383a49da5/research/uriel/experiments/fm06-dirichlet-grh/records/shorter-provider-replay/README.md)

The matched-compute experiment on certificate search remains prospective. [Protocol](records/baseline/protocols/W06_MATCHED_COMPUTE.md)

## Reproduce the results

Use the ZIP above for the paper's evidence and the exact files linked in each chapter. The repository also contains the authored Lean and Python code and the pinned source manifests. [Reproduction guide](reproduction/README.md) · [Track file checksums](SHA256SUMS)
