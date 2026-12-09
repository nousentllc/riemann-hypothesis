# W14C frozen targeted stress protocol

Fix seed 1402026, cap 10^11, cache budget 10^6, cutoffs 2,7,139. Execute the actual archived C++ source (SHA-256 c36f44f53419859ad338678a900872cb2d72152a6b0885d6ca413b3a091c87bb) through a small harness. No change to its arithmetic routines.

- Boundary and 4096 deterministic modular-power tests versus Python exact integers, including the 32-bit branch boundary, odd large moduli, zero exponent, and operands above modulus.
- Exact-order roots and known exponents for 9 odd prime orders, at primes above 1000 and above 2^32; include orders 251,257,263 and 65537 to exercise both sides of the discrete-log branch.
- Actual Work::factor and HarmonicCache::factors(p-1) at targeted moduli, with budget 10^6 (above sqrt(cap)), one-point intervals, and direct trial division reference. Require large residuals for both n and p-1. This is not a long-interval coverage stress.
- Fixed targeted rank pairs with high tame primes, higher powers, wild p² above 2^32, inactive coordinates, mixed factors and at most four columns. Compare original Work::full, W13 certificate checker and independent root calibration with BSGS and determinant-minor expansion. Unlike the small W13 domain, this reference does not enumerate all units. Require full, deficient and zero-dimensional cases. No claims of three formally independent implementations; shared factor/primality helper remains.
- Preserve inputs, exact reference outputs, C++ outputs, certificates, verdict, environment and SHA256SUMS. Fail closed on any mismatch. No expansion after seeing results; subsequent repair or test scope change must be documented. Not proof of the 100B search, parser soundness or external replication.
