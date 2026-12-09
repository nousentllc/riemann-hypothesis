# W12 — modular coordinates and rank soundness (candidate)

The verified W11 theorem concerns minimal-cost pruning; the next gate is the correctness of the prime-order rank predicate used by Work::full in the pinned odd_harmonic.cpp. The new candidate isolates three proof layers.

## Cyclic coordinate arithmetic
If G is finite cyclic with |G|=l*q, the q-power homomorphism has image of cardinality l and kernel equal to G^l (the image of the l-power homomorphism). Inclusion follows from (x^l)^q=x^|G|=1; equality follows from the cyclic-group cardinal formulas. For prime l the image is isomorphic to the additive group ZMod l. At tame p, q=(p-1)/l, and at wild p=l, q=p-1 in U(p^2).

## Concrete wild map
For u in U(p^2) put v=the canonical residue of u^(p-1) modulo p^2. Reduction to U(p) and Lagrange give v=1+p*a with 0<=a<p. The C++ coordinate is a=(v-1)/p, interpreted modulo p. From (1+p*a)(1+p*b)=1+p*(a+b) mod p^2, this is a homomorphism; its kernel is the p-power subgroup. The candidate proves these facts for odd p without relying on floating point or numerical controls.

## Rank criterion
For a surjective homomorphism rho from U(n) to the multiplicative tagging of a ZMod l-module V, assume its kernel is contained in the l-power subgroup. Then span(rho(S)) is proper iff an exact prime-order l character annihilates every tested unit in S. Forward: pull back the proper span, use W06 prime-order annihilator and kill l-powers to force its order to be l. Reverse: a torsion character factors through rho because it kills the power subgroup. Its kernel in V is a ZMod submodule; full span forces it to be trivial. Surjectivity and the kernel condition remain explicit.

## Unclosed obligations
These 14 declarations are candidates until the pinned W12 CI gate passes. The concrete global CRT map (including inactive prime factors), explicit tame discrete-log calibration, wild surjectivity, row-operation and factorization-candidate-list equivalence, and the certificate pilot remain separate. Do not claim verified rank code or a finite record theorem. This is intended as a section of the combined W11–W13 technical report rather than an independent publication.
