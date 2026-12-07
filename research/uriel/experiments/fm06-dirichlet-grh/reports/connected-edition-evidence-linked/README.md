# The Finite Proof and the Open Premise

*From Dirichlet Nonvanishing to Verified Primality*

Justin Candler · Nous Enterprises · v8 · 7 December 2026 · 187 pages

[Read the paper (PDF)](The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive (monograph v7)](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

[LaTeX source](The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility package](The-Finite-Proof-and-the-Open-Premise-v8.zip)

Section 16.6 and Formal Result 16.1 present the joint export accepted by stock Lean and verified con-ron. It proves `FM06.ShortProvider.bach`, `FM06.ShortProvider.miller` and `FM06.ShortProvider.decidesPrime` (all natural inputs), with the three standard Lean axioms only. Stock Lean and source-built con-ron accepted the same 4,960,411,841-byte solution; con-ron additionally justified the separate Mathlib challenge in verified comparison mode. [Exact receipts](../../records/shorter-provider-replay/README.md). The v8 package includes the two Bach and Miller challenge exports, their hashes and the structural comparison across Lean 4.35 and 4.36. The earlier Iowa and linked-candidate runs document the verification history.

[Proof-route diagram](FM06-Proof-Routes-v6.pdf) · [SHA-256 checksums](SHA256SUMS-v8)

**Bach–Huelsbergen record table.** The complete sweep below one billion gives 19 strict records and a maximum of 127, first attained at 313,114,620. [Exact sweep and independent checks](../../records/subgroup-record-sweep/README.md)

Companion reading and reproduction materials include [Three Verifiable Corrections](../supplements/verifiable-corrections/README.md), a standalone 16-page v3 report on Chapters 13, 16 and 17 ([Zenodo archive (v2)](https://doi.org/10.5281/zenodo.24949053)) and [The Change of Directions](../supplements/null-frame-lemma/README.md) for the shorter provider’s divisibility argument.

[Research overview](../../README.md) · [Other reports](../README.md)
