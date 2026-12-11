# Adversarial review of the classical twelve-cell closure

## Verdict and scope

**Verdict: no remaining mathematical blocker identified after the generic-domain repair.** The analytic note, the precise accepted nonprincipal identity, the stated standard analytic foundations and the supplied directed-integer certificates now form a complete conventional conditional computer-assisted argument for the twelve middle exclusions. The argument retains the precise Dirichlet nonvanishing hypothesis P. It does not prove P.

This is a mathematical review judgment about a written argument and reviewed exact computation. It is **not** a claim that the new classical steps or numerical verifier have been accepted by Lean. The absence of external human review is an assurance limitation, not a mathematical premise used to avoid assessing the proof.

The review was performed separately from the analytic drafter. This reviewer authored the new directed-integer numerical implementation, so the remainder rederivation below is an adversarial mathematical recheck rather than an external independent audit of that implementation. No additional numerical experiments were run for this review, and no sealed numerical source, input or output was changed.

Reviewed analytic artifact: `../analytic/ANALYTIC-CLOSURE.md`. Its exact reviewed digest and timestamp are recorded at the end. The nonprincipal theorem was also compared with the retained source `W09NormalizedUnpairedIdentity.lean` and its mathematical statement in the revised manuscript.

## 1. Issue found and corrected

The original generic cell interface required only 0<L0<L1 and set x=2L0²/log²3. That does not imply x>1. The principal contour argument, the positivity of log x, and the asserted positive conductor coefficient use x>1. Thus the generic theorem was missing a real domain condition even though every actual cell had x>430.

The revised interface now requires an integer y≥1 and y<x<y+1, explicitly supplying x>1. Lemma4 now takes m≥2. Theorem7 explicitly excludes m=0 and1 using the positive logarithmic lower bound, including the Lean convention log0=log1=0. These changes repair the general statement without changing any numerical data or actual cell application.

A second clarification was requested and applied for the equivalence between P and classical ERH: either formulate GRH as critical-line location of all zeros of the entire primitive completion, or retain the standard unconditional zero-free boundary result when defining nontrivial zeros only inside the open strip. This is a classical foundation, not a new unproved hypothesis. The direction P⇒the zero-location statement actually used by the proof is sound independently of that terminological clarification.

## 2. Principal zeta formula and the contour limit

The principal formula has the correct positive pole residue at1, negative residues at nontrivial and trivial zeros, and negative double-kernel residue at−a. Zeta has no zero at0, so there is no zeta trivial-zero head there. The factor x^(-a) remains attached to both logarithmic-derivative terms. The Mellin inverse produces exactly (n/x)^a log(x/n); an integral endpoint contributes zero, not a half-weight correction.

The initial interchange is justified by absolute convergence of the Euler logarithmic derivative on Re s=b>1 and integrability of ((b+a)²+t²)^(-1). The kernel point−a is nonzero under the functional equation: the reflected zeta argument1+a is in the Euler-product domain, while sine and gamma factors are finite and nonzero for0<a<1/2.

The horizontal contour estimate needs a **local** zero count, not merely N(T)=O(T log T). The revised note supplies this explicitly. I checked Hasanalizade–Shen–Wong, Corollary1.2/equation1.5: its Riemann–von Mangoldt error is O(log T), which gives O(log T) zeros, with multiplicity, in every fixed-width high interval. Deleting neighborhoods of radius c/log T around those ordinates leaves a good height when c is sufficiently small.

The difference of the Hadamard logarithmic derivatives at s and2+iT has summands

    (2+iT−s) / [(s−rho)(2+iT−rho)].

On a fixed horizontal strip the numerator is bounded. Nearby zeros contribute O(log²T): there are O(log T) of them, and the chosen ordinate is at least c/log T from each. More distant unit bands contribute a convergent sum bounded by a constant times sum_(j≥1)log(T+j+2)/j²=O(log T). The gamma/rational terms and the Euler derivative at2+iT add at most logarithmic/bounded terms. Thus the horizontal integrals vanish as claimed for each fixed left boundary.

The left boundary Re s=−R is taken at positive odd R. There cot(pi s/2) is bounded, the reflected Euler derivative has real part1+R≥2, and the digamma estimate is uniform in the right half-plane. After t=(R−a)u, the remaining integral is O(log(R+2)/R). Multiplication by x^(-R) makes it vanish because x>1. The order of limits is correct: first horizontal heights for fixed R, then R→infinity. No unjustified simultaneous uniformity in the conductor or modulus is required.

Under RH, the zero residues are absolutely summable by the reciprocal-square denominator and zero count. The trivial residues have a geometric tail. Zeta conjugation makes its zero sum real. Therefore the displayed principal identity follows with no residual contour term.

## 3. P, completed zeros and own-character Hadamard normalization

For a primitive nonprincipal character, the completed function is entire. P excludes its zeros to the right of the critical line because the gamma factor is finite and nonzero there. The functional equation transfers any completed zero to the left of the line to a zero of the conjugate character to the right. P applies to that conjugate character as well. This proves critical-line location. In particular, the completed value at0 is nonzero; the apparent gamma pole is canceled by the trivial zero, rather than producing an extra completed zero.

For zeta, P at the principal character modulo1 excludes zeros to the right, with the pole at1 explicitly excepted. The entire xi function has nonzero values at0 and1 after the known pole cancellation, and its functional equation supplies the left-half reflection. These are standard properties of zeta, not extra assumptions of the desired bound. For induced characters, the additional Euler factors cannot vanish when Re s>0 because their subtracted terms have modulus less than1.

The own-character normalization is sound. It does **not** assert that a complex character's zeros are conjugation invariant. Its analytic symmetry is

    F_chi(s) = epsilon_chi conjugate(F_chi(1−conjugate(s))).

At a nonzero point on the critical line, differentiation shows that F'/F has zero real part. In the genus-one logarithmic derivative, the combined terms1/(s−rho)+1/rho converge locally absolutely. At the chosen critical-line point, each first reciprocal has zero real part. The separate real series of1/rho also converges absolutely under P. Taking real parts therefore eliminates the real Hadamard constant legally. It never separates a possibly divergent imaginary reciprocal series.

At sigma=1+a, every reciprocal real part equals(a+1/2)/[(a+1/2)²+gamma²]. Hence multiplying their sum by sqrt(x)/(a+1/2) bounds the absolute powered-zero family termwise, retaining multiplicities. No factor of two is lost or introduced through pairing. The analogous zeta expression correctly includes both polynomial-factor terms1/sigma and1/(sigma−1).

## 4. Reflection, coefficients and large-prime decomposition

I rederived the comparison from the two normalized identities. The reflection derivative has the required positive D'_conjugate_chi(sigma) term: differentiation is performed in the complex argument before setting s=−a. The real parts at positive sigma equal those of the original character by its absolutely convergent Euler series.

The conductor coefficient is exactly K/2+E log x and is positive. The coefficient of Re chi(p^j) in the Euler component is

    −log p [K+E(log x+j log p)] p^(−j sigma),

and the smoothing difference contributes a further nonpositive coefficient. The j factor in the derivative is j(log p)², not j²(log p)². All coefficients underlying the cost are nonnegative.

The baseline decomposition is an equality before relaxation. Assigning baseline1 for small primes and−1 for large primes yields a small-prime correction(1−t)C and a large-prime correction−(1+t)A. The latter is nonpositive because−1≤t≤1. It is therefore safe to omit it from the upper bound. This explicitly accounts for the infinite large-prime Euler contribution; no missing large-prime top-k tail is left.

For each small prime, every exponential prime-power term remains present. Only the smoothing term is restricted by p^j<x. The complete geometric identities used for Fp and the paired costs retain the high powers, including those exceeding x. The absolute convergence at sigma>1 justifies all prime/power rearrangements.

The paired phase maximum is valid for every character phase. In the endpoint branch, the difference from2C1 factors as(1+z)[C1−2C2(1−z)]≥0. In the other branch, the difference from the unconstrained vertex value is(C1+4C2z)²/(8C2)≥0. If branch selection is uncertain, the latter remains a valid upper bound for every real z. Taking the minimum of certified upper bounds remains safe. The optional quadratic restriction is absent from this proof dependency chain.

## 5. Gamma family, conductor budget and finite threshold

The character gamma head is retained:1/a² in even parity and x^(-1)/(1−a)² in odd parity. The zeta family starts at2. Its bound by x^(-2)/[(2−a)²(1−x^(-2))] follows termwise. Dropping every character term after its head after negation increases the upper baseline, so this is a valid relaxation. No uncontrolled positive gamma remainder is omitted.

The conductor/suppression partition is correct. A conductor prime contributes Fp. An ambient-modulus prime outside the conductor contributes at most Vp. Those outside-conductor primes are distinct and coprime to the conductor, so their product times the conductor divides m. This justifies subtracting c_f log p **only on that branch**. The maximum max(Fp,Vp−c_f log p) merges the two branches safely.

The charged set is a subset of primes below x and a subset of the prime divisors of m. The primorial comparison log P_(k+1)>L1 therefore bounds its size by k. There is no assumed monotonic ordering of real prime costs. The threshold inequality is a direct finite sum of u≤tau+max(0,u−tau); it remains true at ties and for arbitrary subsets.

## 6. Uniform exact-cell transfer

Each cell fixes x from its exact lower endpoint and retains its exact smoothing parameter. The natural y is proven to satisfy y<x<y+1. Therefore p≤y and p<x define the same prime set. The proof never replaces the real smoothing argument by y or y+1.

For any modulus in the closed logarithmic interval, the positive conductor coefficient permits replacement of log m by its upper endpoint L1. The primorial comparison also uses L1. All other analytic quantities are fixed by the cell. Consequently the strict rational margin applies uniformly to every modulus and every possible obstruction character in that closed interval. Separate strict margins are supplied for both possible parities.

The exact adjacent endpoints agree, the first cell overlaps the logarithms of integers above the finite cutoff, and the last cell extends beyond58. The finite and tail results may therefore meet the twelve middle exclusions without an uncovered natural modulus. All numerical strings, including extended decimal representations of a, are interpreted as exact rational inputs.

## 7. Adversarial mathematical review of the elementary generator

The following are mathematical checks of the algorithms and error inequalities, not additional executions.

| Component | Remainder or direction checked | Finding |
|---|---|---|
| Dyadic arithmetic | Integer floor/ceiling at scale2^256, all four products; reciprocal excludes zero; exact integer-square-root correction | Correct outward directions, including negative reciprocals |
| Logarithm | Reduction r in[1,2), z=(r−1)/(r+1) in[0,1/3];100 terms; positive tail≤9/[4·201·3^201] | Valid; tail uses the exact rational z domain even when its interval rounds upward |
| Exponential | Reduction to abs(t)≤1/2; degree96; error≤2·2^(-97)/97!; repeated squaring | Valid; exp(abs(t))≤1/(1−abs(t))≤2 supplies the constant |
| Machin pi |128 arctan terms; next-term bound1/[257 q^257], q=5,239 | Valid; tangent addition and the first-quadrant choice fix the identity |
| Sin/cos |96 terms on abs(t)≤1; next-term bounds1/193! and1/192! | Valid alternating Taylor bounds |
| Eta transform |0≤b_k(s)≤1 from the positive Gamma integral;104 terms and tail≤2^(-104) | Valid uniformly at the positive evaluation arguments |
| Zeta derivatives | Integral majorant M_k(s); central errors h²M3/6 and h²M4/12, h=2^(-20) | Valid; all s−h remain>1 |
| Digamma |log X−1/X≤psi(X)≤log X; exact shift by2048 | Valid decreasing-sum/integral comparison |
| Trigamma |1/X≤psi'(X)≤1/X+1/X²; recurrence includes the negative-argument head | Valid; only negative argument lies in(−1/4,0) and shifts safely |
| Prime costs | Complete prime list; exact first excluded power; upper F/V and lower saving before max; upward decimal rounding | Safe for the intended arithmetic upper envelope |

For the derivative majorant, on t in[n−1,n], n≤2t, n^(−s)≤t^(−s), and log n≤log t+1. Integration yields the explicit factorial sum M_k. The symmetric Taylor remainder gives1/6 for the first central difference and1/12 for the second; both constants and directions are correct. The sign of the reflected zeta derivative is also correct.

For psi and psi', the shift recurrences retain the negative-argument pole contribution rather than silently discarding it. These are deliberately wider elementary bounds than the direct Arb special functions. Their width explains the small difference between the two margin calculations; no unknown asymptotic error constant enters the certificate.

No mathematical error was found in these remainder claims. The code's ordinary software trust remains a computational assurance issue. The static exact checker alone validates only arithmetic conditional on the supplied enclosures; the enclosure generator and its mathematical bounds supply the additional justification. This distinction is retained rather than promoting a JSON consistency check into a transcendental proof.

## 8. What is now complete, and what is not

At the written classical computer-assisted level, the formerly implicit analytic implication is now derived: under P, every admissible obstruction satisfies the defect inequality; the fixed directed-integer certificates contradict it in each of the twelve cells. No desired cell exclusion or extra analytic cancellation premise is inserted as an assumption. The standard analytic foundations are independently established theorems, not unresolved hypotheses of this research program.

At the Lean level, the finite integer aggregate has now been compiled and its actual identical proof stream accepted by stock Lean and verified con-ron. The retained receipts identify1,368,017 bytes,192 declarations,36 theorem records and no axiom declarations; SHA-256 `ff1c37ef03e887ade181d0b606bcb43f89f9158352399397dfd80fc022a41173`. Its six scalar claims per cell give72 facts:12 list counts,12 threshold sums,24 strict inequalities and24 gap equalities. I read those receipts; I did not run the checkers. This gate does not prove prime-list completeness or the transcendental enclosures. The new principal comparison, quantitative zero/gamma estimates, Euler coefficient assembly and validation of real-function bounds still require their actual formal terms and accepted compilation. A generic threshold lemma proves only its own finite inequality; it does not silently formalize the analytic chain. The unchanged accepted global theorem therefore retains its literal MiddlePremises until the new constructor is integrated and checked.

The appropriate disposition is a **complete internally reviewed classical conditional proof with explicit computational evidence**, alongside an **incomplete formal implementation of that new closure**. External specialist review and proof-byte replay may improve assurance, but they are not substitutes for identifying a concrete mathematical gap. This review found and repaired the domain guard; it found no further such gap.

## Primary references checked

- Lamzouri, Li and Soundararajan, corrected arXivv3,§2, equations(2.1)–(2.4): entire completions, functional equation and Hadamard normalization. https://arxiv.org/html/1309.3595v3#S2
- Hasanalizade, Shen and Wong, *Counting zeros of the Riemann zeta function*, Corollary1.2/equation(1.5): explicit Riemann–von Mangoldt error sufficient for the local zero count. https://arxiv.org/pdf/2107.06506
- The earlier numerical review cites NIST DLMF for zeta reflection and gamma recurrence; this red-team pass rederived the elementary remainder inequalities directly.

## Artifact identity

Reviewed analytic SHA-256: `016507f516d09d576deed574ee5699570f9354c357f05fbdc95739632a8b491c`.  
Review recorded UTC: `2026-12-11T00:27:16.759934+00:00`.  
The final analytic wording explicitly fixes the completed-zero ERH convention, the nonnegative integer k, and the domain 1≤k≤|U| for the optional kth-threshold choice; these clarifications preserve the reviewed argument. The final application and remaining formal construction were checked again.

New numerical sources and evidence remain at the hashes in their existing manifest. Only this review and the final manifest refresh are written by this task.
