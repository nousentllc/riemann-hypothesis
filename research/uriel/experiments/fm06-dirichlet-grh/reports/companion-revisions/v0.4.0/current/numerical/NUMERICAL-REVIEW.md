# Numerical and quantitative review of the twelve original middle cells

## Disposition

The missing two-precision phase reproduction is complete. The original paired/all-angle numerical comparison is now supported by a standard-library directed-integer implementation with explicit series remainders, complete per-prime upper-cost certificates, a small integer/rational certificate checker, and a different Arb special-function cross-check. All twelve cells and both parities pass. No common analytic sign or normalization error was found in the reviewed assembly.

This improves the numerical proof interface. It is not an accepted Lean construction of `MiddlePremises`, external peer review, or proof that arbitrary characters satisfy the analytic inequality from which the certificate starts. The coordinating analytic task handles that implication; the formal task handles the finite threshold bridge and compilation. This task did not modify the frozen manuscript or historical evidence.

## 1. Uniformity over each closed modulus interval

The exact strings L0, L1 and a are retained. In particular, parameters such as `0.42000000000000004` are exact rationals, not rounded displays of 0.42. Every cell has 0<a<1/2. Define its fixed real cutoff

    x = 2 L0² / log²(3),  sigma = 1+a.

The calculation does **not** evaluate the formula at a varying x=2 log²(n)/log²(3). The fixed x is used for every modulus with L0≤log n≤L1. Its natural cutoff y=floor(x) is separately enclosed with strict y<x<y+1. Thus the prime sets p<x and p≤y coincide, and y<x≤2 log²(n)/log²(3). This is the correct uniform transfer to the actual natural-cutoff cell statement; replacing x by y in the analytic formula would require a new justification.

The positive coefficient c_f=K/2+x^(-a)log x, with K=2 sqrt(x)/(2a+1), permits c_f log n≤c_f L1. The only other population-dependent relaxation is cardinality: if P_k is the product of the first k primes, log P_(k+1)>L1 forces omega(n)≤k. The program encloses these logarithms and checks log P_k≤L1<log P_(k+1). Every interval is closed, adjacent exact endpoints agree, the first lower endpoint is below log(10,000,001), and the final upper endpoint is above58. The accepted finite range through10,000,000 and tail from58 can therefore meet these twelve cells without a gap. This numerical coverage check does not replace the already available formal endpoint/coverage lemmas.

## 2. Prime-power costs, phase domains and large-prime treatment

For each small prime p<x, the cost contains all j≥1 exponential terms. Only the finite smoothing term is restricted by p^j<x. The program stores the last included and first excluded prime powers and checks the strict cutoff separation. It sums the infinite parts with the exact geometric identities sum z^j=z/(1−z) and sum j z^j=z/(1−z)², where z=p^(-sigma)∈(0,1). No prime-power exponential tail is silently truncated.

Let w1=C_(p,1)>0 and w2=C_(p,2)>0. Writing z=cos(theta), the first two phase costs are w1(1−z)+2w2(1−z²). Their concave maximum on [−1,1] is 2w1 when w1≥4w2 and is w1+2w2+w1²/(8w2) otherwise. If an interval cannot certify the first branch, the unconstrained vertex expression is a safe upper bound. Each remaining phase term is at most twice its nonnegative cost. Hence

    Q_p(all phases) ≤ min(2F_p, M_p + 2(F_p−w1−w2))

is an upper enclosure for the unrestricted phase supremum when its right side is evaluated outward. More precisely, the implementation takes the minimum of two certified **upper endpoints**; it does not compare uncertain numerical midpoints. The certificate uses this all-angle bound for both character parities. Odd prime-order characters are quadratic, but that additional restriction is not a dependency of these certificates.

The fresh phase audit confirms the earlier unrestricted/quadratic distinction: the two recorded phase alternatives exceed D(pi) by intervals (0.261878868144,0.261878868145) and (1.275885989239,1.275885989240), at both256 and384 bits. A quadratic two-phase maximum cannot bound an unrestricted angular supremum.

There is **no omitted-prime top-k tail** for p≥x. Those entire Euler-series contributions have already been relaxed to character real part −1 in the baseline and absorbed into the zeta terms minus finite Phi sums. The charged set J is defined only by small primes p<x dividing the conductor or ambient modulus. Thus J is a subset of the complete finite prime universe. This must remain explicit in the analytic bridge. High powers of a small prime still carry their full exponential costs even when p^j≥x.

## 3. Conductor saving and threshold certificate

For conductor primes the increment is F_p. For ambient-modulus primes outside the conductor it is bounded by V_p. Since those latter primes are distinct and coprime to the conductor, their product times the conductor divides n. Multiplying the resulting logarithmic budget by c_f≥0 gives the saving c_f log p only on that latter branch. The correct merged cost is

    b_p = max(F_p, V_p−c_f log p).

The implementation encloses F_p from above and c_f log p from below before taking this maximum. It rounds the resulting upper cost upward to an integer u_p at scale10^12. This preserves the direction of every inequality. Sorting uncertain real costs is unnecessary.

Choose tau_num as the kth-largest integer upper cost. For any J contained in the supplied prime universe with |J|≤k and tau_num≥0,

    sum_(p in J) u_p
      ≤ k tau_num + sum_(p in U) max(0,u_p−tau_num).

This follows termwise from u≤tau+max(0,u−tau). The right side equals the sum of the k largest upper integers, including ties. The certificate retains both the per-prime upper integers and this exact threshold sum. A generic formal threshold lemma can consume these data without trusting a sorting implementation.

For each parity, the certificate encloses

    A_kappa = x/(1+a)² − B_kappa − c_f L1

from below by lhs_lower_num/10^12. Its final obligation is the integer inequality lhs_lower_num>threshold_sum_num. All24 comparisons hold. Given the analytic defect inequality x/(1+a)²≤B_kappa+c_f log n+sum_J b_p, the above finite bounds yield a contradiction uniformly over the entire cell. The numerical certificate itself does not establish that analytic premise.

## 4. Analytic assembly scrutinized

Subtracting the real part of the nonprincipal formula from the zeta formula yields the positive zeta main term. The Hadamard zero bounds contribute K times the real reciprocal-zero sums. The conductor coefficient is K/2+E log x. Reflection gives

    D_chi(−a) = −log(f/pi) −psi((kappa−a)/2)/2
                −psi((1+a+kappa)/2)/2 −D_conjugate_chi(1+a),
    D_chi'(−a) = −psi'((kappa−a)/2)/4
                 +psi'((1+a+kappa)/2)/4 +D_conjugate_chi'(1+a).

The derivative in the second line is with respect to the complex argument before substituting −a. Its final sign is positive. The real parts at positive real arguments can be expressed using the absolutely convergent Euler series. Their coefficients in the character values are nonpositive; setting large-prime values to −1 therefore relaxes upward. The finite Phi1 and Phi2 corrections account for assigning the small-prime baseline value1. Phi2 uses j(log p)², not j²(log p)².

The negative-shift gamma head remains present. The positive zeta trivial tail is bounded by x^(-2)/((2−a)²(1−x^(-2))); the character contribution is bounded above after negation by −x^(-kappa)/(kappa−a)². For even characters this includes −1/a². Omitting that head would change the bound and its margin. The remaining character trivial terms are nonnegative before negation, so dropping them is a valid upward relaxation.

The principal formula requires its own pole argument and cannot be obtained by substituting a principal character into a theorem that excludes it. Likewise, summability of zero/gamma families does not itself provide the explicit quantitative constants used here. These remain analytic dependencies, not numerical assumptions discharged by positivity.

## 5. Exact directed-integer arithmetic

Every interval is [l/2^256,u/2^256] with integer endpoints. Addition/negation are exact at this scale. Products use all four endpoint products and floor/ceiling division by2^256. Reciprocals require the interval to exclude zero and use floor/ceiling of2^512 divided by the appropriate endpoint. Square roots use integer square roots with a verified upward correction. Thus the elementary arithmetic is reducible to integer inequalities, independent of platform floating-point rounding.

The following functions have explicit remainders:

- **Logarithm:** reduce a positive rational endpoint to2^k r, 1≤r<2; put z=(r−1)/(r+1)∈[0,1/3]. Sum100 terms of log r=2 sum z^(2j+1)/(2j+1). The remaining positive tail is at most9/[4(201)3^201]. Enclose log2 by the same series at z=1/3. Endpoint monotonicity encloses the interval logarithm.
- **Exponential:** reduce by a power of two until |t|≤1/2, sum through degree96, and add the symmetric bound2(1/2)^97/97!. The factor2 follows from exp(|t|)≤1/(1−|t|)≤2. Repeated squaring restores the original argument with outward arithmetic.
- **Pi:** Machin's identity pi=16 arctan(1/5)−4 arctan(1/239), using128 alternating terms and the next-term remainder1/[(257)q^257]. The identity is fixed by the tangent addition formula and the first-quadrant range.
- **Sine/cosine:** only arguments of magnitude at most1 are accepted. Ninety-six Taylor terms use next-term bounds1/193! and1/192!, respectively. The actual reflection angles lie strictly between−pi/4 and0.

All constants and inputs are exact rationals; no machine float literal enters these mathematical calculations. The elapsed-time logging is operational metadata and does use the platform timer.

## 6. Zeta and gamma remainder bounds

The Euler-transformed eta series has nonnegative finite differences b_k(s)≤1 for real s>0 by the Gamma integral. With104 terms its positive tail is at most2^(-104). For s>1 division by1−2^(1−s)>0 yields a zeta enclosure. All evaluation arguments s±2^(-20) stay above1.

For k≥1, absolute convergence and integration over[n−1,n] give

    |zeta^(k)(s)| ≤ M_k(s)
       = sum_(j=0)^k binom(k,j) j!/(s−1)^(j+1).

M_k decreases with s. Central differences with h=2^(-20) therefore have derivative errors at most h²M_3(s−h)/6 and h²M_4(s−h)/12. These symmetric errors are added before constructing zeta'/zeta and zeta''/zeta−(zeta'/zeta)². Forward differences and all cancellation occur in outward integer intervals, not floating approximations.

For positive X, log X−1/X≤psi(X)≤log X and1/X≤psi'(X)≤1/X+1/X² follow from decreasing-integrand comparisons. Shifting by2048 and applying exact recurrence relations encloses the required gamma terms. The only negative argument is in(−1/4,0); shifting it once into the positive domain uses psi(u)=psi(u+1)−1/u and psi'(u)=psi'(u+1)+1/u². These deliberately coarse tails account for most of the width between elementary and Arb margins.

The generator reflects zeta at−a using the trigonometric functional equation, retaining both derivative signs. The cross-check instead evaluates direct Arb zeta Taylor coefficients at−a and1+a and direct lgamma coefficients. Every saved enclosure contains that different route's value. This reduces numerical implementation risk but cannot invalidate an incorrectly shared high-level analytic formula by itself.

## 7. Exact outputs and review limits

The twelve elementary even/odd lower margin numerators are in `threshold-certificates.csv`. Their minima at scale10^12 are17114226387959 and4077466734281. Direct Arb evaluation with the same integer cost envelope gives first-cell margins17.119683352655727425… and4.082923055379336508…, consistent with the historical sharper values and the wider elementary bounds.

The exact checker validates complete trial-division prime lists, natural floors, recorded primorial comparisons, nonnegative costs, prime-power cutoff membership, upper-cost rounding, threshold identities and all strict margins. It rejects two mutation controls. It treats the supplied real-function enclosures as inputs; generation of those enclosures is checked by the explicit integer algorithm and corroborated by Arb, not by a current Lean proof.

Before claiming kernel-checked closure, the proof must connect the universal analytic defect inequality to the character/cutoff hypotheses, and either formally verify the interval generator/remainder lemmas or independently prove the specific transcendental bounds used in the data. The generic threshold arithmetic is only one part of that chain. No compiler or axiom-audit status is inferred from the present numerical PASS.

## Primary references consulted

- NIST DLMF§25.4.2, zeta reflection formula: https://dlmf.nist.gov/25.4.E2
- NIST DLMF§5.15.1 and§5.15.5, trigamma series and polygamma recurrence: https://dlmf.nist.gov/5.15
- Python-FLINT0.9.0 real-ball documentation: https://python-flint.readthedocs.io/en/stable/arb.html
- FLINT ball-arithmetic guarantees and representation: https://flintlib.org/doc/guide/types/ball-arithmetic.html

The elementary series and remainder arguments above are stated directly so the proposed certificate route is inspectable independently of those software descriptions.
