# W14D.9 — Packed-prime bounded arithmetic refinement

The high 10M group reached the 900-second proof timeout while source compilation and the arithmetic preflight passed. Candidate optimization changes only primeFast: use the existing structural checker for p≤3162 or p>10M, and one gcd against the product of the 446 primes ≤3162 for 3162<p≤10M. For p in that interval a composite has a prime divisor at most sqrt(p)≤3162. Conversely no larger prime divides the product. Thus the candidate is an exact refinement, not a probabilistic primality test. Product identity must be verified by the Lean kernel, and primeFastSpec/primeFastEq must prove equality on *all* inputs including out-of-range and composites. Downstream factor/route/rank proofs are recompiled unchanged. No new axiom or native computation. Preserve prior accepted FastArithmetic source unchanged.

The primary experimental design is a matched-width comparison at 1M high and 10M low/mid/high groups, all exact same producer data and target caps as W14D.7. Record kernel proof wall/user CPU and peak RSS; the failed high baseline is right-censored at 900 seconds. Do not treat extrapolation as measured improvement. New gate is candidate until terminal results. The full 10M campaign is not submitted from these pilots alone; an accepted faster checker and an admissible partition are required. In particular, at 10M the previous 1M theorem cannot discharge lower conductors because its cost threshold differs.

Reference: pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, Nat.minFac_sq_le_self, Nat.Prime.coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq and List.dvd_prod. The mathematical proof is elementary; no priority claim.

## Exact partition and repair

[Partition receipt](PARTITION-RECEIPT.json): independently enumerated 1,000 contiguous groups covering 3..10M at the actual 10M budget, all exact totals reconcile, no failures. Source and CSV archived in Library. Initial packed-prime run failed a membership equivalence proof; repaired [run 48480120258](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48480120258) submitted. No new K or runtime claim.

## Packed arithmetic accepted and production submitted

[Packed kernel receipt](PACKED-KERNEL-RECEIPT.json): four matched groups and exact prime equivalence pass; measured 10M middle proof 9.29× faster, highest at least 10.3×. [Production protocol](PRODUCTION.md), [run 48485480115](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48485480115), 100 batches × ten groups. Full 10M aggregate, last mixed band and R still open. Consistent module identity required when combining packed and previously checked legacy modules.
