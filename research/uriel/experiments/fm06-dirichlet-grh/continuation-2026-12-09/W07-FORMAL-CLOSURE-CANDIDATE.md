# W07 formal-closure candidate (2026-12-09)

Status: **uncompiled candidate at commit creation**. This branch is isolated from the archived public research head 539c4f5500715044b294b22f2289c5452175d615. The original six declarations are retained; this note is not a proof receipt. The pinned CI must compile and audit every target before any result is promoted. Independent proof-export replay remains separate.

## Mathematical result and scope

Let l be an odd prime and f a positive conductor. For a primitive complex Dirichlet character of exact order l, the classical classification is

    f = l^(2 epsilon) product_i p_i,
    epsilon in {0,1}, each p_i != l prime and p_i = 1 mod l,
    the p_i distinct, k + epsilon >= 1.

The new Lean candidates prove the arithmetic lifting, primitive wild exclusion, prime-divisor shape, and exact-order necessity (in prime-divisor form). They do not yet prove sufficiency or the counting theorem.

### Constructive lifting

Write n=p²t, p|t, p>=3. Each unit u in the kernel modulo pt has a representative u=1+pt a. In Z/nZ, t³=0 (t=ps and t³=p²t s²), and p²t=0. The pinned mathlib lemma ZMod.exists_one_add_mul_pow_prime_eq gives (1+ta)^p = 1+pt(a+pb)=u. The root z=1+ta is a unit because z times z^(p-1)u^(-1) equals 1. Thus an order-dividing-p character kills the reduction kernel, factors through pt, and cannot be primitive at n.

The previous primitivePrimeStep implies that a prime p dividing f either divides f exactly once with l|p-1, or is l with exponent at least two. The new exclusion forces exponent exactly two in the latter case. At f=1 there is only the trivial character. Exact order excludes it. This yields the stated necessity by unique factorization.

### Sufficiency and counting (classical proof; not Lean-checked)

CRT splits the unit group at prime powers. At a tame factor p, its cyclic unit group has order p-1. There are l homomorphisms to the complex lth roots of unity, of which l-1 are nontrivial and primitive modulo p. At the wild factor l², the cyclic unit group has order l(l-1). There are l homomorphisms to the lth roots of unity, and every nontrivial one is nontrivial on the order-l kernel of reduction modulo l, hence primitive modulo l². Choose a nontrivial local character at each factor. Their CRT product has exact order l and conductor f: if it factored through a proper divisor, at least one local component would factor through a proper prime-power divisor, which is impossible. Conversely a primitive character has nontrivial components at every prime-power factor; local order divides l. Consequently the number of exact-order-l primitive characters is (l-1)^(k+epsilon). Each cyclic subgroup of order l has l-1 generators; primitivity is preserved by a nonzero power modulo l, since that operation is invertible on l-torsion. The number of such lines is (l-1)^(k+epsilon-1). For f=1 the exact-order count is zero, not one.

These classical statements are standard consequences of CRT and cyclic units and are not a historical priority claim. The conductor classification does not prove unconditional Dirichlet GRH.

### Verification gates

1. Pinned stock Lean compilation and explicit audit of ten declarations, with no sorryAx or unexpected axioms; source and audit blob identities and SHA-256 bound to the commit.
2. Independently replay exported proof objects against the pinned environment. A CI source check is not independent replay.
3. Formalize local character counts, CRT assembly and exact conductor, and the free action of the nonzero powers on the order-l characters.
4. Update the authoritative research index and manuscript only with verified claims. Preserve W08/W10 prospective evidence and W09 independent review obligations.

No W10 numerical replay, independent export replay, manuscript v9 generation or external publication is claimed by this candidate.
