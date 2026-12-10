# Dirichlet GRH, subgroup bounds and primality

**Current status:** [FM-06 authoritative research ledger](RESEARCH-LEDGER.md) supersedes all dated status summaries below. Historical counts and claims are retained for provenance. Consult the ledger for accepted results, open obligations, and next execution gates.


*FM-06 | Nous Enterprises research*

How can Dirichlet nonvanishing be used to obtain explicit bounds on witnesses outside proper subgroups, and ultimately a provably correct, terminating primality test? FM-06 develops the finite certificates, formal implications and computational methods needed to connect these results in Lean.

## The Finite Proof and the Open Premise

**Current manuscript · v8 · 187 pages · 7 December 2026**

[Read the paper (PDF)](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [LaTeX source](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility package](reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.zip) · [Proof-route diagram](reports/connected-edition-evidence-linked/FM06-Proof-Routes-v6.pdf)

[Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive (monograph v7)](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

**Wave A · 10 December 2026.** The W09 uniform-tail audit passed all 37 named declarations. The global envelope passed all 27, and a separate job accepted the three lower-witness declarations already included in that set. All 51 audit regression tests passed under normal and optimized Python. The original twelve-cell numerical result is unchanged, with 25 malformed or altered inputs rejected and both phase counterexamples reproduced.

**Corrected W09 working paper · v0.2.1 · 18 pages.** The full paper and source/checks packet distinguish unrestricted and quadratic phase costs throughout the conductor-saving and top-k argument. The original v0.2.0 collection, v8 monograph and deposited v7 retain their identities. The new version remains an author-review working revision.

**Verified archival scope.** The original 10M producer completed all 100 batch jobs successfully. All 100 original production ZIPs were preserved and freshly retrieved across two disjoint snapshots, totaling 21,046,042,081 bytes. Their job, attempt, source artifact, release asset, digest and byte identities match the complete producer inventory. Ten additional accepted-job archives also passed readback. The 1M independent replay remained in progress at the 04:03:28 EST observation.

The four arguments of globalSharp remain explicit, comprising FinitePremise, MiddlePremises, LLSOutside and TailArithmetic. Full100 resource testing and finite-proof composition belong to the next wave. The original twelve-cell certificate remains the control for any separately frozen 27-cell investigation.

[Current ledger](RESEARCH-LEDGER.md) · [Wave A evidence](reports/technical/Wave-A-2026-12-10/README.md) · [Corrected W09 paper and packet](reports/research-synthesis-v0.2.1-w09/README.md).

## Historical continuation checkpoints

The 9 December and earlier 10 December local-gate notes are preserved in [the pinned original project index](https://github.com/nousentllc/riemann-hypothesis/blob/a96e7937bb8ec22c4e63a8d7f2824393c7b9436b/research/uriel/experiments/fm06-dirichlet-grh/README.md). The current ledger separately records completed gates, their exact scope and deferred alternatives.

## What the study establishes

- **Finite certification.** FM-06 replaces all fifteen native-computation trust dependencies in the pinned LLS finite reduction, certifying 16,927 scheduled blocks over `3 ≤ q < 2^2500` (not an enumeration of individual moduli). Stock Lean and verified con-ron accepted the conditional Bach and Miller consequences.
- **Subgroup bounds and primality.** Stock Lean and verified con-ron accepted the same 4,960,411,841-byte export. It contains the discharged Bach and Miller bounds and the all-input correctness theorem for the terminating Lean primality test. All three proofs use `propext`, `Classical.choice` and `Quot.sound`. Con-ron's verified comparison accepted 493,483 solution declarations and justified the three theorem obligations plus the reference function declaration in the 15,990-record challenge. [Replay evidence](records/shorter-provider-replay/README.md)
- **Numerical and mathematical refinements.** The paper examines exact rational cutoffs, the limitations of floating-point schedules, bounded subgroup witnesses, and a comparison with the Bach–Huelsbergen record table.
- **Formal verification at scale.** Independent replay and matched experiments identify significant resource bottlenecks in large Lean proof exports, including memory growth within a single kernel call.

The earlier community-port runs and linked candidate are documented in Chapters 9–11 and 16. The sharp-coefficient companion's analytic reduction awaits independent specialist review.

## Research contributions and related work

FM-06 contributes the finite certificate and schedule-composition proofs, the terminating rational-enclosure cutoff reference, separate Mathlib challenge specifications and mutation controls, and the integrated proof and systems experiments. Sernau's readable development, based on Alpöge's original formal work, supplies the analytic nonvanishing theorem; the pinned LLS, Ankeny and Miller projects supply the conditional mathematical framework. See Formal Result 16.1 and Chapters 1, 14–17.

- [amrehan/grh-miller, November 23](https://github.com/amrehan/grh-miller/tree/e3e573a104d39b2f211a68dd5f1b64829942fa6b) gives coefficient-2 Miller witnesses and a correct executable using a conservative integer cutoff; its coefficient-2 character form allows nonunits. Its all-moduli unit-subgroup result has bound 270(log q + 1)².
- [Sulmone's bridge, November 29](https://github.com/sulmone/ai-research-gpl/tree/a22563e63fed56397881bb3e33e18603b9e0b2a8/grh-lean-bach-bridge) removes eight native-computation dependencies for the 21/5 unit-subgroup bound and identifies the fifteen-chunk LLS interval route as unresolved at that revision.
- [Rayn-McLean's sharp-bound work](https://github.com/HaveMindHive/bach-sharp-stepA/tree/294e3d3431d8e14102b00c0f7dabf9b764326350) reports partial conditional coverage at 2/(log 3)², retaining native-computation assumptions. FM-06's separate sharp-coefficient companion awaits specialist review and formalization.

These are source-level comparisons of pinned projects, not an exhaustive historical priority claim. The all-input theorem concerns the Lean reference, not universal verification of the Python port or a uniform polynomial bound on exact rational refinement.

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
| [Unified research handoff](handoff/README.md) | Current continuation state, exact Reviewer 2 recovery and portable-bundle identity |
| [Reports](reports/README.md) | Current paper, companion studies and previous editions |
| [Three Verifiable Corrections v5](reports/supplements/verifiable-corrections/README.md) · [Zenodo archive (v2)](https://doi.org/10.5281/zenodo.24949053) | 19 pages on the full record sweep, the Miller cutoff and the matched Mathlib import benchmarks |
| [The Change of Directions v3](reports/supplements/null-frame-lemma/README.md) | 12-page prose proof of the null-frame lemma and divisibility count, including the exact minimum congruence cost |
| [Post-Sernau Dirichlet GRH](reports/supplements/post-sernau-dirichlet-grh/) | Supplemental analytic investigation at modulus three |
| [Research records](records/README.md) | Finite certificates, subgroup calculations and proof experiments, organized by topic |
| [Reproduce the results](reproduction/README.md) | Source pins, replay commands and checker results |
| [Shorter Dirichlet proof](SHORT-GRH-ASSESSMENT.md) | Completed joint replay using Luke Sernau's development |

This work builds on Levent Alpöge's Dirichlet nonvanishing development and its community port, the LLS, Ankeny and Miller reductions, and Andrew Sutherland's independent verification work. Cinna Davis shared the repository lead that initiated this study. The manuscript documents the human–AI collaboration and research contributions.


**W14E.5 final accepted status:** 418 audited declarations / 175 independently replayed. [Final receipt](reports/technical/W14E5-Global-Representation-v0.1.0/FINAL-KERNEL-RECEIPT.json) · [Completion roadmap](reports/FM06-COMPLETION-ROADMAP-2026-12-09.md). Supersedes the pending final-gate prose above; no full finite kernel theorem.
