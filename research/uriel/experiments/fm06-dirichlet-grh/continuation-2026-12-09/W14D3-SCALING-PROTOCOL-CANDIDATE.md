# W14D.3 proposed scaling protocol — not yet executed

## Boundary

W14D.1 (d4b113c6a4c553dec56ccd5016e237bd17d04c10, 29 audited roots) establishes routing completeness, interval extraction and adjacent composition. W14D.2 attempts the typed full certificate checker and eliminates the assumed per-pair soundness premise. The final natural-key arithmetic implementation at 488a5fba8b8948c03d989793d57587705c753c64 must pass pinned Lean and the frozen 3..63, y=13 kernel pilot before D.3 is accepted as a new research result. The independent integer preflight has 42 listed, three pruned, 39 checked pairs; no failures. This protocol is a design, not a result.

## Trusted boundary

A full certificate needs a finite prime factorization, root per active tame prime, selected eligible-prime row labels, canonical entries and a right inverse modulo l. No producer rank bit is trusted. Accepting a product of prime powers forces the true factorization; distinct active coordinate keys are derived by the checker. An invertible matrix excludes duplicate selected rows without requiring a separate uniqueness premise. An empty coordinate index is sound when all factors are inactive. A zero or missing factorization rejects for n >= 3. Byte parsing/normalization and finite block supply are still separate from the typed theorem.

## Competing implementations

H1: full per-pair certificates stored and rechecked. Most direct, but storage lower bound from 84,105,786,217 historical tests is 1,345,692,579,472 bytes at 16 bytes each (1.35 TB decimal), before labels, factorizations and proof objects.

H2: deterministic block regeneration, with verified factorization and root tables reused across pairs. Store the generation protocol, input identity, verified range and a proof (or independently replayable proof stream) for each block, not just a digest of computed outcomes. Producer may be untrusted; the checker must re-establish every arithmetic condition and the block theorem must be kernel-checked. This reduces retained data if proofs can be compressed/replayed, not necessarily computation.

H3: a certified sieve or alternate enumerator proving whole families cannot be minimal costs. This could reduce the total number of checked candidates, but requires stronger coverage/omission theorems and empirical accounting. Do not assume it is faster before measurements.

## Proposed next experiment (freeze before measuring)

1. Define factorization-indexed shape/order routing and prove equality with the already checked natural-number route under the supplied-factorization equality. If using p-1 or gcd factorization tables, independently validate the product and primality of every support entry. Test deliberate wrong product, duplicate key normalization, absent candidate order and missing modulus.
2. Refine modular exponentiation to a bounded-residue binary algorithm; prove agreement with the residue-ring reference. Separately assess a certified primality strategy for large prime factors; a fast unchecked probable-prime test is not a proof. Reuse certificates where possible.
3. Benchmark bounded blocks at y=13 and 139, with size levels 64, 512 and 20,000, recording number of input moduli, routed/shape-pruned pairs, checks, coordinate dimension, producer and checker CPU time, peak RSS, proof/export bytes, and success/failure. Include W14C targeted large arithmetic cases, not just low n. Use independent direct closure for small n and pinned C++ differential controls where appropriate. If a domain has genuine obstructions, record them rather than treating the exclusion theorem as false negative.
4. Require kernel proofs of positive interval acceptance only on explicitly verified intervals; any deficient or missing certificate is a rejection, not evidence of absence. Do not alter cap, cutoff, or exclusions after observing results without labeling a new protocol.
5. Compare H1/H2/H3 by exact coverage, measured resource growth, and replayability. Keep hashes of original data, source identities, toolchain, compiled artifacts and audit logs. No linear extrapolation to 100B without checking whether workload and proof-size growth remain comparable.

No full-scale execution, numerical record theorem or unconditional GRH claim. The combined W14 technical paper should record this protocol alongside observed results only after tests run; retain W11-W13 separately.
