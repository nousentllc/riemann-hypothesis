# W14A/B — concrete certificate interpretation (candidate)

Parent c215710d11fb963c4d64b3ec39cb02a77622e3fc: combined W11–W13 report PDF and ZIP archived, run 48292237898 passed both build and archive. PDF SHA-256 737c78a1b49c7bd510adc9dd8e70e4a29444cd164448b917a17887c0b04bc651; ZIP SHA-256 1a977fe7eaaad9bd10eea9f8a7c0a015f8a855fec95dd5822c93ddc1456051f3.

## Frozen mathematical route

1. Use unique factorization of a finitely supported exponent certificate (prime support and reconstructed product) rather than trusting C++ factorization.
2. Lift calibrated tame maps to arbitrary positive exponents by actual unit reduction, and the wild Fermat map from level p². In both cases the lifted map is onto an order-l scalar group; cyclic cardinality identifies its kernel as l-powers. Inactive factors have group cardinality coprime to l, including the noncyclic 2-primary group.
3. Use Mathlib's finite ZMod.equivPi prime-power CRT and prove that each unit projection is the actual residue reduction (ring-hom uniqueness). Active coordinates form a dependent subtype of the prime factor set; inactive factors need not appear as columns. Prove the exact product map onto and its power-subgroup kernel using local choices. This avoids an unchecked recursive ordering assumption.
4. Interpret an inverse matrix with actual eligible-unit row witnesses, or a nonzero annihilator evaluated on all eligible units. Compose exclusion at the minimal cost modulus with the W06 cost characterization and W11 candidate theorem. The odd branch tests inflated characters at the cost, not just primitive characters modulo that cost.

The 17 named roots are source-level candidates; no verified status until CI passes. W12 pinned to e2760f6e3e5e3c4e859bb6d5fc6d928387957215, 20 accepted roots; W11 and W07 pinned transitively by the build. The local-root family and row identities remain explicit premises, not yet a complete parser for W13 JSON. Need formal assembly of the tame/wild cases, exact row-check arithmetic, candidate-order coverage and the quadratic branch. No numerical sweep or claim of a formal 100B theorem. Preserve combined report v0.1.0, consolidate W14 into the next report when its scope stabilizes.
