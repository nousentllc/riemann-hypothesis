# Dirichlet GRH, subgroup bounds and primality

*FM-06 | Nous Enterprises research*

How can Dirichlet nonvanishing be used to obtain explicit bounds on witnesses outside proper subgroups, and ultimately a provably correct, terminating primality test? FM-06 develops the finite certificates, formal implications and computational methods needed to connect these results in Lean.

## The Finite Proof and the Open Premise

**Current manuscript — v4, 171 pages (5 December 2026)**

[Read the paper (PDF)](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.24888042) · [alphaXiv](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

[LaTeX source](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.tex) · [Reproducibility package](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v4.zip)

## Main findings

- **Finite certification.** All fifteen original finite schedules, comprising 16,927 blocks, have been certified without their former native-computation axioms. Stock Lean and verified con-ron accepted the conditional Bach and Miller consequences.
- **Subgroup bounds and primality.** The discharged Bach bound and the separately checked arithmetic implication establish, by matching the same independently specified premise, that the terminating exact-cutoff Miller reference returns true precisely for prime natural-number inputs.
- **Numerical and mathematical refinements.** The paper examines exact rational cutoffs, the limitations of floating-point schedules, bounded subgroup witnesses, and a comparison with the Bach–Huelsbergen record table.
- **Formal verification at scale.** Independent replay and matched experiments identify significant resource bottlenecks in large Lean proof exports, including memory growth within a single kernel call.

The complete linked primality export has not obtained a kernel verdict: both attempts stopped at the local memory guard. Source-built con-ron accepted the full provider and discharged bounds; the full stock Lean provider and discharged-bound replays were interrupted. The sharp-coefficient companion's analytic reduction awaits independent specialist review.

## Reading guide

| Interest | Chapters |
| --- | --- |
| Mathematical construction and finite certification | 1–4, 15–17 |
| Dirichlet nonvanishing and proof dependencies | 5–9 |
| Kernel performance and reproducibility | 9–11, 16 |
| Exact arithmetic and the primality test | 12–16 |

## Research materials

| Resource | Description |
| --- | --- |
| [Reports](reports/README.md) | Current paper, companion studies and previous editions |
| [Research records](records/README.md) | Finite certificates, subgroup calculations and proof experiments, organized by topic |
| [Reproduce the results](reproduction/README.md) | Source pins, replay commands and checker results |
| [Shorter Dirichlet proof](SHORT-GRH-ASSESSMENT.md) | Follow-up using Lars Sernau's development |

This work builds on Levent Alpöge's Dirichlet nonvanishing development and its community port, the LLS, Ankeny and Miller reductions, and Andrew Sutherland's independent verification work. Cinna Davis shared the repository lead that initiated this study. The manuscript documents the human–AI collaboration and research contributions.
