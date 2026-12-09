# W11 — finite certificate bridge (candidate)

This wave uses the actual pinned W04 odd_harmonic.cpp (SHA-256 c36f44f53419859ad338678a900872cb2d72152a6b0885d6ca413b3a091c87bb), the W06 inverse-obstruction theorem (source repaired by recorded W06 patch), and the independently replayed W07 count/necessity source 448121ad0e29a5a77983471d1b3dc7456d7f6ae0. It is isolated from the 43-target line-count candidate.

## Intended verified boundary

If a primitive odd-prime-order character has minimal obstruction cost m=f*product of suppressed primes <= y, the suppression product is squarefree, contains no conductor prime, and contains no prime > y. Therefore a square in m is necessarily the unique wild prime square, no cube divides m, 4 does not divide m, and each prime > y which occurs simply has l|p-1. If there is no square, a tame conductor prime supplies a candidate l. The theorem states these tests in a pointwise form, before proving the code's gcd/prime-factorization implementation equivalence.

The final composition theorem uses W06 fails_iff_primitiveCost, partitions prime orders into 2 and >=3, bounds the positive odd cost by the original modulus and hence the cap, and exposes the quadratic exclusion and odd-candidate exclusion as explicit premises. These are mathematical statements about costs; not assertions that the current integer receipts discharge them.

## Next obligations

1. Verify the 11 W11 roots in the pinned toolchain.
2. Derive exact modular coordinate maps (tame p-th residue exponent, wild Fermat quotient), their surjectivity/kernel, and CRT relation to the l-torsion dual. Prove row-span/rank soundness for the eligible primes and certify the implementation's order list, including its gcd shortcut.
3. Develop a small independently checkable finite-certificate format (factorization, rank witness, cost enumeration/coverage); pilot it at small caps with deliberate negative controls. Do not assume the C++ aggregate counts are proof objects or substitute native_decide. The 100B result remains exact computation under archived reductions, not an end-to-end Lean record theorem.
4. Formalize quadratic cost enumeration and endpoint/envelope composition. Only then pursue full-scale certificate generation, checking and independent replay.
5. Preserve earlier records and distinguish formal counting/obstruction reduction from analytic GRH obligations and publication status.

No numerical sweep was rerun here; no canonical branch or manuscript was modified.
