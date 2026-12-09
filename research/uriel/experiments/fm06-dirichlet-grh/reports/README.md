# Papers and companion studies

**Current status:** [FM-06 authoritative research ledger](../RESEARCH-LEDGER.md) supersedes all dated status summaries below. Historical counts and claims are retained for provenance. Consult the ledger for accepted results, open obligations, and next execution gates.


## The Finite Proof and the Open Premise

*From Dirichlet Nonvanishing to Verified Primality*

Justin Candler · Nous Enterprises · v8 · 7 December 2026 · 187 pages

[Read the manuscript (PDF)](connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [LaTeX source](connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility package](connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.zip) · [Proof-route diagram](connected-edition-evidence-linked/FM06-Proof-Routes-v6.pdf)

[Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive (monograph v7)](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

The manuscript develops the finite certification argument, the two Dirichlet-nonvanishing consequences, the exact Miller reference and the independent replay experiments. The manuscript records both checker verdicts for the combined Bach, Miller and primality replay. Formal Result 16.1 identifies the three Lean declarations. The final solution uses only the three standard Lean axioms; source-built con-ron checked it in verified comparison mode against the separate Mathlib challenge. The related-work discussion distinguishes the unit-subgroup bound, the Miller witness domain and conservative versus exact integer cutoffs. [Replay evidence](../records/shorter-provider-replay/README.md)

**Bach–Huelsbergen campaign (9 December 2026).** All-order computational certification now reaches **100 billion / 24 strict records / maximum 167**. All 88 remaining shards and the aggregation gate passed. W06 has five source-checked roots, W07 has 43 dual-kernel-verified roots, W11 has 11 source-checked roots and W12 has 20 source-checked roots. W13 reports a 2,604-certificate bounded pilot. The complete numerical theorem remains open. W08 gives the exact finite quadratic-null expectation 3,886.7774 versus 190 observed failures at cutoff 97; W09 reduces the sharp-constant middle certificate to seven inherited intervals. [Current continuation checkpoint](../continuation-2026-12-09/README.md) · [W07–W09 report](../continuation-2026-12-09/REPORT.md) · [Historical campaign](../bach-huelsbergen/README.md). The portable continuation ZIP (64-entry manifest) has SHA-256 `60b656ae5169d0f07ea9d7ba5ea639b00913d4dd1fe0042fc93b2fcfab136e29`; hosted artifact IDs and hashes are in the continuation README. The ZIP itself is not imported here. 

## Technical reports

[W07: Primitive Dirichlet Characters of Odd Prime Order, v1.0.0](technical/W07-Conductor-Classification-v1.0.0/README.md). All 43 named roots passed source and independent export verification. LaTeX source and report-package build are in the report folder; The numerical certificate is separate. Author review pending.

[W11–W13: From Character Obstructions to Certified Computation, v0.1.0](technical/W11-W13-Certified-Character-Obstructions-v0.1.0/README.md). 31 accepted new roots and a 2,604-certificate pilot; full coverage and independent W11/W12 replay remain open.

## Companion studies

[Unified FM-06 handoff](../handoff/README.md) · [Recovered Reviewer 2 manuscript sources and protocol](../handoff/reviewer2-recovery/INDEX.md).

| Study | Subject |
| --- | --- |
| [Three Verifiable Corrections v5](supplements/verifiable-corrections/README.md) · [Zenodo archive (v2)](https://doi.org/10.5281/zenodo.24949053) | 19 pages on the full record sweep, the platform cutoff discrepancy and matched exporter tests on two Mathlib imports |
| [The Change of Directions v3](supplements/null-frame-lemma/README.md) | 12 pages on the null-frame lemma, the divisibility count and the exact minimum congruence cost |
| [Post-Sernau Dirichlet GRH](supplements/post-sernau-dirichlet-grh/) | Supplemental analytic study of cancellation for the nonprincipal character modulo three |
| [Inside One Lean Kernel Call](../records/provider-declaration-logging/expanded-edition/FM06-Inside-One-Lean-Kernel-Call-Expanded.pdf) | Expanded 46-page study of declaration-level memory growth |
| [Bach–Huelsbergen Table 1](Legacy%20Reports/connected-edition-table1-review/edition/companions/Bach-Huelsbergen-Table-1.pdf) | Record-table comparison, errata and finite calculations |
| [Bach Theorem 3](Legacy%20Reports/connected-edition-bach-companion/Bach-Theorem-3.pdf) | Sharp coprime-witness coefficient; analytic reduction awaiting specialist review |

## Previous editions

[Legacy Reports](Legacy%20Reports/README.md) contains the superseded manuscript editions and earlier milestone reports, including their original sources and accompanying packages.

[Research overview](../README.md) · [Reproduction guide](../reproduction/README.md)
