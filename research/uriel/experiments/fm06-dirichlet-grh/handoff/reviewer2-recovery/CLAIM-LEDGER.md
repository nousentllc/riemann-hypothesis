# Claim and release ledger

| Claim | Current evidence | Remaining qualification |
|---|---|---|
| 19 strict records on [3,10^9−1] | Full independently implemented fixed-envelope verification, 19 two-sided endpoint checks, 1000 contiguous receipt blocks, zero failures | Mathematical/program checks within collaboration; no external-team reproduction or machine formalization of verifier |
| All n covered | 628,964,789 direct checks; 262,364,539 divisor reductions; 108,670,669 exponent reductions | Coverage by proved reductions, not 999,999,997 direct threshold computations |
| Local algorithm comparison | 15,810 explicit-closure self-tests; 256 uniform high-range HNF/BSGS checks, plus archived 526 point checks | Sample checks are not the completeness proof; new sample compared to envelope, not entire original array |
| Full histogram and exact array | Prior same-code full sweep replay matched archived digests | Not independently recomputed by fixed-envelope method |
| 1993/2023 table comparison | Archived original transcription; freshly inspected 2023 errata | 1993 scan unavailable; request author copy before formal original-table correction |
| Ancillary a and a' | Candidate formulas reproduce all 38 errata cells to six decimals with rigorous directed rounding; candidate 19-row table | Original definitions not inspected; do not assert definitive replacement of historical ancillary columns |
| Exact logarithmic separation | NW Theorem 1 specialization, b-bit n: distance >= exp(-350000 b ln(6b)) | Ordinary mathematical derivation, no Lean proof, no novelty priority claim |
| Polynomial-time cutoff | Directed dyadic Horner precision O(b log b), schoolbook complexity O(b^3 log^3 b), workspace O(b log b) | For specified algorithm, not existing Lean implementation or measured worst case |
| Finite implementation checks | 7854 archived endpoints match; 224 new inputs 128–8192 bits match wider enclosure | Finite checks, not evidence of changed primality verdict or superiority to safe conservative schedule |
| Exporter two-cache evaluation | Frozen archived benchmark receipts; prior issue #58, PR #59, core #16672, second-cache report credited | No discovery or remedy priority; no fresh large replay; con-ron N=1 pair; no complete sorryAx dependency census |
| Evidence adequacy proposal | Perspective with concrete examples and prospective controlled protocol; exact conditional planning power | No observed effect, no preregistration or model/human runs |
| Publication/distribution | All four revised PDFs and sources compiled locally; parent and previous drafts frozen | No repository changes, publication deposits, issue comments, or emails |

## Release sequence

1. Ask Eric Bach for the 1993 source and historical ancillary definitions, and review the reconstructed result with him. External replication remains desirable.
2. Submit quantitative cutoff derivation to a specialist for independent mathematical review; search priority carefully; do not imply Lean verified the new complexity theorem.
3. Prefer a concise, credited follow-up to the existing Lean issue rather than a standalone novelty claim.
4. Treat perspective as a nonempirical essay until a separately frozen protocol is executed.
