# Joint replay using Sernau’s shorter provider

The pinned readable provider (`72fead102f663d5c7a407964a13dc0cf9d977207`) and the narrowed FM-06 consumer compiled together under Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

[The Change of Directions](../../reports/supplements/null-frame-lemma/README.md) explains a null-frame lemma from the pinned readable provider and supplies a separate computational check of its congruence cost and coverage model.

Stock Lean and verified con-ron accepted the same 4,960,411,841-byte export. It contains the discharged Bach and Miller bounds and the all-input correctness theorem for the terminating Lean primality test. All three proofs use `propext`, `Classical.choice` and `Quot.sound`.

| Check | Disposition | Wall time | Peak RSS |
| --- | --- | ---: | ---: |
| Stock Lean `leanchecker --from-export` | Accepted | 70 min 08.29 s | 11.54 GiB |
| Source-built `con-ron --verified --compare` | Accepted 493,483 solution declarations and matched all three theorem roots | 13 min 44.54 s | 4.95 GiB |

The comparison log records 15,990 serialized challenge declarations and justification of four obligations: the three theorem roots and the reference function declaration. This is one verified comparison-mode run, not an additional standalone con-ron proof-only replay. The stock timing includes post-check hashing. The checkers ran sequentially. Read the [Lean types and axiom output](application-build.log), [proof-bearing root inventory](integrated-roots.json), [stock receipt](application-stock.json), [con-ron comparison log](application-compare.log), and [combined verification receipt](verified-joint.json).

The combined NDJSON stream has SHA-256 `7449de79b0ce3d17208f8cabdf519af37e161a228c43b6fd8211480d7bab5ecc`. [Before](integrated-before.sha256) and [after](integrated-after.log) receipts identify the inputs checked by both kernels. The [compressed-proof receipt](short-applications-archive.json) records the separately retained 800,844,971-byte Zstandard file and its lossless readback. The repository contains the proof sources and receipts. The large binary is retained outside ordinary Git.

The [manuscript's reproducibility ZIP](../../reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v7.zip) contains `manuscript/evidence/shorter-provider-replay/FM06-Short-GRH-Replay-v2.zip` with the source reconstruction, exact dependency pins, compatibility patches, replay commands and full run logs. [Lean application entry point](ShortApplications.lean) · [Independent challenge](ShortChallenge.lean)
