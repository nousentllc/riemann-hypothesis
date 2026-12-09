# W13 prospective bounded certificate pilot, frozen before execution

Fixed domain: all integers n=3..512, all odd primes l dividing the directly counted |U(n)|, and cutoffs y in {7,13,31,47}. No post-result threshold tuning. Independently count units by gcd; obtain order list by trial factorization of that count. This includes nonminimal costs, so Work::check pruning is tested only on the logically appropriate subset.

Three separate routes per tuple:
1. Producer computes local modular coordinates, chooses a basis and inverse for full rank or a nonzero annihilator for deficient rank.
2. Verifier checks the factor product and primality by trial division, expected input tuple, root order, exact modular coordinate identities, and either R*R_inverse=I or a nonzero null vector with complete eligible rows. It never calls row reduction, discrete-log search, or the reference subgroup closure. The producer and verifier share parsing/arithmetic helper functions; they are not two independent formal implementations.
3. Direct subgroup closure of U(n)^l with eligible primes checks the result without CRT or rank. Compare both with actual pinned C++ Work::full, at all four compiled cutoffs.

For each cutoff, if n is divisibility-minimal among moduli with any odd-order failure, require Work::check(n) returns 3. Any returned 3 must have a direct odd failure. Do not require all nonminimal failed moduli to pass the necessary minimal-cost pruning. The direct reference order list and closure are intentionally small and slow.

Eight rejection controls: inverse corruption, coordinate corruption, bad factor product, wrong modulus, invalid eligible prime, zero annihilator, missing eligible row, invalid tame root. Require every control to reject; positive full/deficient examples must occur. Require exact tuple coverage and no mismatch. Save full certificates, C++ result tables, environment, source, immutable commit, manifest and counts. No claim of external replication or Lean correctness, no extrapolation to 100B, no publication promotion.

Pinned C++ source: W04 checkpoint 107a1194d4f48458a66340935fb889d03b13ab09; SHA-256 c36f44f53419859ad338678a900872cb2d72152a6b0885d6ca413b3a091c87bb. This is a bounded implementation-differential experiment in the combined W11–W13 technical report.
