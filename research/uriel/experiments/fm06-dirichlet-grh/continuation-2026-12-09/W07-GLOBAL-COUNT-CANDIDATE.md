# W07 verified 20-root checkpoint; global count candidate

## Verified checkpoint (immutable)

- Commit: 54f5e2a24ccf53ccfe0a72cb04ac55071e017dd2
- Workflow: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48272092504
- Artifact: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48272092504/artifacts/16268560396
- Artifact SHA-256 (workflow reported): d4d5f6f9c77924e57780da3dfe27a260d6c30dfb659acba8607bb950d991d863
- Lean 4.35.0; mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
- Source blob 495503c162432d1045c7c1bc7b2c5ef764743525; SHA-256 8d068f4c815a6fc5c1ee555c10747b0279db0e63c9f46acb8d6f184de9a5ef89
- Audit blob db0310356590ef17c5c9a08773e40f6363cb6df4; SHA-256 89b2fcc9898ab6b19c1e9ebd57cc07fb7e373236eb19bd95e60e7f0ee20669dc
- 20/20 audited targets accepted, every axiom subset of {propext, Classical.choice, Quot.sound}. 8/8 audit regression tests passed. Stock Lean source check only.

## New candidate (14 additional roots)

Integer-valued arithmetic functions A and P, normalized at zero, implement the verified conductor partition as A = zeta * P in the Dirichlet convolution algebra. Multiplication by mu gives P = mu * A; multiplicativity of A follows from CRT and that of P from multiplicativity of mu. At p^(a+1), the divisor sum telescopes to P(p^(a+1)) = A(p^(a+1)) - A(p^a). The local torsion value is l iff (p=l and a>0) or l|p-1, otherwise 1. Hence the local primitive count is l-1 at exponent 2 for p=l and at exponent 1 for tame p with l|p-1; zero otherwise. Multiplicativity gives the exact prime-factor product. A separate equivalence restricts to exact prime order for n>1. At n=1 the primitive torsion count is 1, not an exact-order count.

The 34-target source is a candidate until successful pinned checks. The character-line quotient, explicit shape/exponent corollary and independent export replay remain open. No claim of unconditional GRH.
