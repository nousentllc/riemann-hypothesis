# W14E.5 — Global representation and actual obstruction-cost composition

Technical checkpoint v0.1.0 · 9 December 2026 · Justin Candler / Nous Enterprises LLC. Base 012ebf94648e1c7ffec807a5e1e118c3eb168c48. Formal gates are candidates until exact terminal receipts.

The desired representation is forward only: every primitive order-two character at conductor f≥3 yields s with fundamentalBit(s,f)=true and χ(q)=(primeSymbol(signedInteger(s,f),q)) for every prime q, including q dividing f (zero). No converse is necessary for safe exclusion.

**Proof structure.** The previously checked conductor constraints give f=e k with e∈{1,4,8}, k odd squarefree: if f is odd take e=1; if 8|f take e=8, since 16∤f; otherwise the even conductor is divisible by 4 but not 8. Odd prime square exclusion yields squarefree k. For the odd core, strong induction strips any prime p|k. Squarefreeness gives gcd(p,k/p)=1. Actual CRT factorization and forward local primitivity yield two primitive 2-torsion factors; the prime factor is the unique nonprincipal quadratic character and the smaller factor is represented inductively. At level 1 the principal character is primitive and has signed core 1. The CRT evaluation identity holds on all residues: on units it is the checked inflation identity, while on nonunits the global value and at least one local value are zero. This is necessary for exact suppression support, not just on eligible primes.

Define primeSymbol(D,q) by the Legendre symbol at odd prime q and Mathlib chi8(D) at q=2. Its multiplicativity in D and the accepted prime-star transport imply the odd-core representation T=∏p*, |T|=k, T≡1 mod4. The two-primary representation supplies d=1,-4,8,-8, with all prime values including the conductor-zero at two. D=dT. If e=1, D is odd squarefree and congruent 1 mod4. If e=4, D/4=-T is squarefree and congruent 3 mod4. If e=8, D/4=±2T is squarefree since k is odd and squarefree; its residue is 2 mod4. The exact accepted fundamental-bit specification yields the reference bit, and the signed magnitude gives D.

**Cost binding.** For χ²=1, the nonzero nonidentity condition is equivalent to χ(p)=-1. For a duplicate-free complete list L of primes p≤y, the W06 suppressed finset equals the filter of L by negativeBit; hence obstructionCost(f,y,χ)=f·suppression(s,f,L). This is an equality with the actual historical definition, not a new analog. Given A≤n≤B, n>0, cost divisibility implies cost≤B and a multiple in the interval. Complete signed enumeration plus its empty result contradicts that witness. Positivity of n and exact completeness/nodup of L are explicit. No numerical count or hash proves emptiness.

The representation module consumes the conductor restrictions already verified in W14E reference, but a new import of that theorem and composition into the all-order generation theorem must still be checked. The cost module is separate; the 10M-scale optimized checker, full finite evaluation, directed log composition, independent replay and specialist review remain open.

Human–AI collaboration: Justin Candler directs scientific priorities and acceptance standards; ChatGPT assisted proof design, implementation, experiments and reporting. No claim of new priority for the classical discriminant correspondence; contribution is the proof-producing path to actual cost exclusion.

## Executed bounded end-to-end audit (N)

All levels 1–2048, seven fixed prime cutoffs (2, 3, 7, 13, 31, 97, 167). Enumerate all square-quotient linear characters from actual cosets, verify each basis action on every unit, find actual conductor by testing every divisor kernel. For each primitive nonprincipal character infer the discriminant sign from its value at -1 (not from the signed-discriminant classifier); compare every residue and every prime through 167 with the independently implemented signed numerator symbol. Evaluate the actual suppression cost from direct character values and independently from D using BigInt. For every modulus 3–2048 and all cutoffs, compare the number of direct nontrivial quadratic annihilators to the number of induced primitive discriminant costs dividing the modulus. The latter uses the complete independently checked signed-discriminant inventory. Count incidences rather than merely existence.

| Metric | Exact count |
| --- | ---: |
| moduli | 2048 |
| allQuadraticTorsion | 10678 |
| primitiveNonprincipal | 1248 |
| primitiveSignatures | 1278951 |
| nonunitChecks | 379767 |
| primeValueChecks | 48672 |
| costChecks | 8736 |
| inducedCountChecks | 14322 |
| identityChecks | 2512260 |
| distinctDiscriminants | 1248 |
| signParityChecks | 1248 |

Primitive signed shapes by two-exponent: odd 829, four 209, eight 210. All comparisons agree.

| Cutoff | Direct quadratic incidences | Cost-divisibility incidences | Distinct obstructed moduli |
| ---: | ---: | ---: | ---: |
| 2 | 6849 | 6849 | 1871 |
| 3 | 4730 | 4730 | 1518 |
| 7 | 1467 | 1467 | 743 |
| 13 | 282 | 282 | 218 |
| 31 | 1 | 1 | 1 |
| 97 | 0 | 0 | 0 |
| 167 | 0 | 0 | 0 |

The nonempty control n=10,y=2 has 1 direct obstruction(s); omitting D=5 or duplicating its suppressed prime 2 changes the cost prediction to 0 and 0. Other controls cover the sign of the odd core, the two choices at 8, conductor-zero signs and nonfundamental 9. The quotient route independently constructs signatures, but shares the standard integer arithmetic domain; this is not external replication. All modular products at this cap fit exactly in JavaScript integer arithmetic; costs use BigInt. No full kernel certificate or all-order result follows from the audit.

Reproduce: node experiment.js > reproduced.json; compare the exact output with verdict.json.

## Final assembly candidate

The cutoff monotonicity needed for the W09 final band is immediate from W06: if C_Y(χ)|n, f|n and χ is trivial on every eligible prime through Y. For y≤Y, it is trivial on the subset through y; the reverse W06 equivalence gives C_y(χ)|n. Thus excluding the quadratic cost at 97 suffices to exclude it at the all-order cutoff 167. The separate candidate integration module binds this argument and the previously accepted conductor restrictions to the actual raw odd certificate; see FORMALIZATION.md. It is not an acceptance of any full-band finite computation.

**Evidence-status addendum:** the symbol/shape gate and actual W06 cost gate passed (13 and 4 distinct named roots). See SYMBOLS-KERNEL-RECEIPT.json and COST-KERNEL-RECEIPT.json. The cost theorem is now K at its explicit representation/list/interval/emptiness scope, while the global representation and final mixed-cutoff integration still require their terminal receipts. The direct numerical audit remains N. Prior failed gates and exact repairs are preserved.

**Terminal status addendum:** both final runs passed. The previously conditional representation/cost composition is now accepted at its actual formal statement: general forward primitive quadratic representation and mixed-cutoff all-order certificate under explicit finite acceptance hypotheses. See [final receipt](FINAL-KERNEL-RECEIPT.json). No full finite certificate or independent replay.