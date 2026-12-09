# W14E.4 — CRT factorization, local primitivity and executable sign semantics

Justin Candler · Nous Enterprises LLC · 9 December 2026 · technical checkpoint v0.1.0. Base 1fd2b814918f4dea88d80995035eeeb7eed44e9c. This report records classical derivations and bounded arithmetic checks; formal candidates have separate CI acceptance.

**Status addendum (same date):** the scoped CRT, reference semantics and prime-star transport gates now passed; see [FORMALIZATION.md](FORMALIZATION.md) and [KERNEL-RECEIPT.json](KERNEL-RECEIPT.json). The report's original candidate language below describes the initial checkpoint. The new proof gates establish 34 declarations, not the complete global representation. The numerical verdict field `positiveFundamentals` counts accepted signed shapes across both signs (12,160), not positive discriminants alone; the eight recorded controls are deterministic edge-case checks rather than an adversarial parser audit.

## 1. The dependency we must actually close

W14E.2 proved the necessary local classification (odd prime, 4, 8) and complete signed-list arithmetic under explicit hypotheses. The missing link is **representation completeness**: for every primitive complex quadratic character at conductor f, find a signed candidate D with magnitude f and the same negative-prime support. The exclusion direction alone suffices for W09. A converse is useful for exact character enumeration, but not a prerequisite to rule out all such obstructions. This observation changes the proof-engineering critical path.

For positive coprime m,n, let E:U(mn)≃U(m)×U(n) be the actual CRT unit isomorphism. If χ is a character of U(mn), define α(u)=χ(E⁻¹(u,1)) and β(v)=χ(E⁻¹(1,v)). These are homomorphisms into the target units, extended by zero on nonunits. As E⁻¹(u,v)=E⁻¹(u,1)E⁻¹(1,v), χ=α↑·β↑ as characters after inflation to mn. Torsion χ^l=1 restricts to α^l=β^l=1. The exact first and second projections of E are the unit reduction maps, not merely isomorphic abstract groups.

## 2. Forward primitivity without a dependent kernel argument

Let cα|m and cβ|n be the local conductors. Mathlib's conductor-changeLevel equality and conductor-of-product divisibility give
  cond(χ) | lcm(cα,cβ) | cα cβ.
If χ is primitive at mn, then mn|cα cβ. Since cα|m and cβ|n, multiplication and cancellation (m,n positive) imply m|cα and n|cβ. Hence cα=m and cβ=n. No coprimality premise is needed in the conductor inequality itself; coprimality is essential to the CRT product decomposition. This forward argument avoids transport of arbitrary reduction kernels across dependent CRT factor lists. At factor 1 the principal character is primitive; at any factor >1 a primitive quadratic local character is nonprincipal. This is crucial: forcing nonprincipal characters at level 1 would lose odd conductors.

Classically the reverse conductor product follows because for d|mn, d=d_m d_n, with d_m|m and d_n|n coprime. The reduction kernel under E contains the embedded local kernels; triviality of χ on it forces α and β to factor through d_m,d_n. Thus cα|d_m and cβ|d_n and cα cβ|d. Together with the upper divisibility, cond(χ)=cα cβ. This reverse statement is numerically audited but not a current Lean target.

## 3. Exact sign and shape interface

Let D(s,a)=(-1)^s a (s is a Boolean negative flag, a a natural magnitude). The existing signedResidue uses a%p or (p-a%p)%p. Its ZMod p cast equals D. For r<p the reference square test over z∈[0,p) is equivalent to IsSquare(r:ZMod p), by canonical representatives in both directions. At an odd prime, legendreSym p D=-1 iff nonsquare, and zero is a square, hence the explicit nonzero test does not exclude a genuine negative symbol. At p=2 the Kronecker numerator rule is the residue 3 or 5 modulo 8; this equals negative Mathlib chi8(D), including even D giving zero. Note argument order in Mathlib: legendreSym p D means (D/p).

For a>0 the reference squarefree test over 2≤d≤a is equivalent to Squarefree a: a prime-square divisor yields d in the range; a nonunit square divisor violates Squarefree. The signed-shape predicate is precisely a≥3 and either odd squarefree a with D≡1 mod 4, or 4|a with squarefree a/4 and D/4≡2 or 3 mod 4. Excludes D=1, 0, ±2 and −1. The intended semantic result is the natural magnitude formulation, not a claim to have proved the full complex-character/discriminant theorem. Replacing the reference square scan with a sieve requires another refinement theorem.

## 4. How the remaining global bridge fits

For each odd prime factor p, define p*=(-1)^((p−1)/2)p. For e∈{0,2,3}, choose d₂=1,-4, or ±8 respectively. Using W14E.2 local classification and the forward binary factorization iterated over the squarefree odd part, D=d₂∏p* is fundamental and |D|=f. Quadratic reciprocity gives (p*/q)=(q/p) for odd prime q, including q=p as a zero value; the supplementary law at 2 also transports the sign. The local two-primary factor gives (d₂/q). Multiplicativity produces χ(q)=(D/q) on primes, with zero exactly on conductor divisors. Therefore the suppression set in obstructionCost is the negative-sign subset (all nonzero quadratic values are ±1). For W09's empty-list exclusion theorem, it suffices to construct D and show cost equality, without separately proving injectivity or surjectivity of the discriminant parametrization. The recursive product, integer shape construction and reciprocity transport in Lean remain open after the two proposed gates.

## 5. Executed bounded audit (N)

Directly enumerate square-quotient linear characters for all levels 1–512 (including principal ones), test all divisor kernels for conductors, extract restrictions using actual CRT unit lifts and compare signatures. No assumption of conductor shape in this test. For every ordered coprime split including units at level one:

| Metric | Result |
| --- | ---: |
| Levels | 512 |
| Quadratic torsion characters including principal | 2236 |
| Primitive characters including level 1 | 313 |
| Ordered coprime splits | 2347 |
| Character decomposition checks | 12287 |
| Unit evaluation checks | 1604675 |
| Conductor product checks | 12287 |
| Primitive equivalences | 12287 |
| Primitive positive cases | 1271 |
| Splits with at least one factor 1 | 1023 |

All pass. The reverse conductor product check is deliberately stronger than the forward Lean candidate. The following arithmetic checks also all passed:

| Test | Count |
| --- | ---: |
| Odd-prime signed square/Euler comparisons | 11648 |
| Two-primary signed residue tests | 40002 |
| Signed-prime reciprocity including equal-prime zeros | 1444 |
| Prime-star supplementary checks | 38 |
| Local -4,8,-8 checks | 117 |
| Squarefree tests | 20000 |
| Signed fundamental-shape checks | 40002 |

Eight edge/mutation controls recorded, including level one, the imprimitive nonprincipal conductor-4 character at 8, two primitive characters at 8, principal conductor at 15, zero signs and a sign-sensitive reciprocity example. No statistical interpretation; counts are deterministic. The squarefree comparison uses two integer algorithms; sign reciprocity uses Euler tables, not an external symbolic system.

## 6. Proof engineering and next gate

Two Lean modules are staged: QuadraticCRT (13 named declarations) and QuadraticSemantics (9). Both use actual accepted dependency source bytes; no result is accepted from source submission alone. See FORMALIZATION.md for terminal receipt and repairs as they become available. After acceptance, formalize iterated CRT prime decomposition, signed prime-star transport and the signed discriminant shape product. Compose the representation with W06 inverse cost and W14E.2 emptyExcludes. A separate scalable executable refinement and complete kernel-checked 10M run are necessary; no new W09 finite-band theorem is claimed now. Existing W14E.3 hierarchical candidate is independent.

Reproduce: node experiment.js > reproduced.json; compare with verdict.json. Primary sources: pinned Mathlib DirichletCharacter/Basic.lean (074fc30a352c23648af027143188e48add422cac), Data/ZMod/Basic.lean (aa726b1c3b551100c23970554d93064c758bd8b6), LegendreSymbol/Basic.lean (f88b8b925788eeba5471d905f68f2433af57b11d), QuadraticReciprocity.lean (4c295e625eeea187ed38e21bfc86dbe5015bb4c9), Data/Nat/Squarefree.lean (58b9a1a69213d75acd7590b5a397107192c1cd9a). Classical setting: Davenport, Multiplicative Number Theory, 3rd ed. (2000). No historical priority claim.

Human–AI disclosure: Justin Candler directs scientific agenda, thresholds and publication; ChatGPT assisted proof design, implementation, arithmetic execution and documentation. Human specialist review remains pending.
