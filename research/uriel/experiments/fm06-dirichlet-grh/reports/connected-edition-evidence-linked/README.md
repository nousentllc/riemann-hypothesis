# The Finite Proof and the Open Premise

*From Dirichlet Nonvanishing to Verified Primality*

Justin Candler · Nous Enterprises · v8 · 7 December 2026 · 187 pages

[Read the paper (PDF)](The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive (monograph v7)](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

[LaTeX source](The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility package](The-Finite-Proof-and-the-Open-Premise-v8.zip)

Section 16.6 and Formal Result 16.1 present the joint export accepted by stock Lean and verified con-ron. It proves `FM06.ShortProvider.bach`, `FM06.ShortProvider.miller` and `FM06.ShortProvider.decidesPrime` (all natural inputs), with the three standard Lean axioms only. Stock Lean and source-built con-ron accepted the same 4,960,411,841-byte solution; con-ron additionally justified the separate Mathlib challenge in verified comparison mode. [Exact receipts](../../records/shorter-provider-replay/README.md). The v8 package includes the two Bach and Miller challenge exports, their hashes and the structural comparison across Lean 4.35 and 4.36. The earlier Iowa and linked-candidate runs document the verification history.

[Proof-route diagram](FM06-Proof-Routes-v6.pdf) · [SHA-256 checksums](SHA256SUMS-v8)

**Bach–Huelsbergen record table (monograph baseline).** The complete sweep below one billion gives 19 strict records and a maximum of 127, first attained at 313,114,620. [Exact sweep and independent checks](../../records/subgroup-record-sweep/README.md). The later [Bach–Huelsbergen campaign](../../bach-huelsbergen/README.md) records all-order certification through 12.2 billion, 21 strict records and maximum 139; its 100-billion quadratic-only search and uncompiled W06 Lean candidates are separate. [Continuation handoff](../../handoff/README.md).

Companion reading and reproduction materials include [Three Verifiable Corrections](../supplements/verifiable-corrections/README.md), a separately versioned companion (v5, 19 pages) ([Zenodo archive (v2)](https://doi.org/10.5281/zenodo.24949053)) and [The Change of Directions](../supplements/null-frame-lemma/README.md) for the shorter provider’s divisibility argument.

[Research overview](../../README.md) · [Other reports](../README.md)


## Edition status

This is the frozen v8 monograph, not the latest research-state ledger. Earlier v4–v7 working editions and superseded v5 proof-route figures are retained by [immutable custody links](../Legacy%20Reports/MONOGRAPH-V4-V7-CUSTODY.md). The earlier combined correction record is archived; see the [standalone corrections](../README.md) for their current publication identities.
