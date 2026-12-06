# The sharp subgroup constant in Bach’s Theorem 3

Independent audit of the two notes supplied on 5 December 2026. The proposed result is that ERH implies `G(m) ≤ c (log m)²` for every integer m ≥ 3, where c = 2/(log 3)². Here G(m) is the least threshold at which the primes coprime to m generate its unit group. At m = 3, the trivial subgroup has least outside unit 2, which forces c. The material question is whether another modulus requires a larger coefficient. Bach explicitly raised this question for Theorem 3 on p. 374 of his [1990 paper](https://doi.org/10.1090/S0025-5718-1990-1023756-8).

## Findings by range

| Range | Evidence reviewed | Conclusion |
|---|---|---|
| 3 ≤ m ≤ 10,000,000 | Full integer array compared with a separate C++ implementation of the character-group method. Ball enclosures at all 17 successive strict records. | Equality only at 3, unconditionally, throughout this finite range. |
| 10,000,000 < m ≤ exp(100) | The 18 proposed logarithmic intervals and their smoothing parameters, with two parity cases per interval, independently recomputed using Arb. | All 36 inequalities are strict, conditional on the manuscript’s explicit-formula upper bound. |
| log m ≥ 100 | The prime-outside-a-proper-subgroup statement of [Lamzouri, Li and Soundararajan, Theorem 1.1(1)](https://arxiv.org/html/1309.3595v3#S1.SS1). | Its bound is at most 1.571489083674 (log m)² using the elementary prime-count estimate below. |

The middle range now has a directed-rounding check. The substantive remaining scrutiny belongs to the analytic argument translating ERH to the finite inequalities. No proof-assistant verdict was obtained for this sharp coefficient. The earlier Lean certificates pertain to a different bound.

The endpoint convention matters in the title and abstract. Bach’s printed Theorem 3 (p. 372) gives a strict inequality for x. The sharp witness statement uses ≤. For m = 3, the subgroup {1} and x = 2 satisfy the premise and force equality at c. Therefore c is the smallest coefficient for the weak inequality and the infimum of coefficients for a strict inequality valid at every modulus. Every coefficient greater than c gives a strict inequality under the proposed theorem.

## Finite inputs and record values

All 32 manifest entries in the supplied ZIP verified. The 10,000,001-byte table includes three sentinels for indices 0–2. Its digest matches an independent recomputation of all 9,999,998 values, using prime-power decomposition, finite-field quotient maps and rank tests. Both full-range programs use the character criterion. Direct subgroup enumeration supplied a separate mathematical check through 20,000 in the author’s package. The standalone audit also used Smith normal form on each of the 23 published rows. The 1993 table has four omitted records through ten million and six superseded printed records. Each of the 23 printed threshold values agrees at its own modulus. Determining whether the published high-modulus record list is complete would require further work. [Bach and Huelsbergen, Table 1](https://doi.org/10.1090/S0025-5718-1993-1195432-5)

Between successive strict records, the numerator G(m) is bounded above by the earlier record value and log² m strictly increases. Checking the ratio at 17 moduli therefore establishes its unique finite maximum. The restricted scan from one million has its own starting point. Its maximum is 97/log²(5,053,620) = 0.4071213122… . The table note’s upper bound 0.4071 should be rounded upwards to 0.4072 and restricted to the checked interval [10⁶, 10⁷].

## Checking the analytic reduction

Failure of generation by the primes below x gives a nontrivial character of the finite quotient by the generated subgroup. Its inducing primitive character has conductor f dividing m. It takes value 1 at every p < x with p coprime to m. This reduction also applies when the character has nonreal values.

Subtract the real part of the primitive-character explicit formula from the zeta formula with kernel xˢ/(s+a)², 0 < a < 1. The pole at s = 1 contributes x/(1+a)². If S denotes the weighted prime sum, it is the positive sum in Sζ − Re Sχ that moves to the upper bound. Zeta’s trivial-zero sum enters the upper bound with a positive sign and the primitive character’s with a negative sign. The double pole at −a contributes the derivative of the logarithmic derivative as well as its product with log x. Differentiating the reflected logarithmic derivative yields a negative one-quarter trigamma at (κ−a)/2 and a positive one-quarter trigamma at (1+a+κ)/2. Subtracting the character contribution reverses those signs. For a complex character the reflected series uses its conjugate, whose real prime-power coefficients agree with the originals.

ERH bounds the zero contribution by √x times the sum of the reciprocal squared distances to −a. On the critical line that reciprocal equals 2/(1+2a) times Re(1+a−ρ)⁻¹. Applying the Hadamard identities to the two completed functions gives the terms of the note’s inequality. For primes p ≥ x, allowing the real part to be −1 at every power is a valid upper bound. For an exceptional prime p < x which divides m but not f, the character value has modulus one. The product of those distinct exceptional primes times f divides m. This saves one log p of conductor for each such prime. The remaining κ-dependent terms, conductor allowance and largest k positive prime costs are exactly the quantities tested below. A specialist review should inspect the normalizations, multiplicities and convergence when invoking the explicit formula and the completed-function Hadamard products. The explicit-formula basis is [Bach, §§3–4](https://doi.org/10.1090/S0025-5718-1990-1023756-8).

## A grid-free numerical certificate

The verifier reads the exact written endpoints, smoothing parameters and claimed primorial counts from the supplied JSON. It calculates x, enumerates all primes and small powers below x, derives k from successive primorials, and checks coverage from the first untreated integer through log m = 100. It imports no functions from the supplied programs. All transcendental evaluations use Arb real or complex balls at 160-bit precision. Each prime cost is rounded upwards before sorting. The final margins are rounded downwards to multiples of 10⁻¹².

Write F = Σ Cⱼ for the nonnegative coefficients attached to one prime. The tail of the infinite prime-power sums for F is accounted for by exact geometric identities. The elementary bound ΔQ ≤ 2F already gives a minimum margin of 0.010932376228 for odd characters and 13.047692673504 for even characters. This calculation uses no trigonometric optimization.

For a larger margin set u = cos θ. The first two terms of ΔQ become C₁(1−u) + 2C₂(1−u²). Its maximum for −1 ≤ u ≤ 1 is 2C₁ if C₁ ≥ 4C₂, and otherwise C₁ + 2C₂ + C₁²/(8C₂). The remaining terms contribute at most 2(F−C₁−C₂). The resulting lower bounds across all 18 intervals are **4.082923055379** for odd characters and **17.119683352655** for even characters. Both minima occur on the first interval. The submitted 4.486… minimum comes from a tighter angle-dependent bound. The enclosed calculation proves the strict positivity required by the manuscript through a different estimate.

## An elementary upper-tail check

Write L = log m ≥ 100 and k = ω(m). For k ≤ 31, k/L ≤ 0.31. For k ≥ 32, m is at least the product Pₖ of the first k primes. The sequence (log Pₖ)/k increases with k, and (log P₃₂)/32 > 100/31. Hence k/L ≤ 0.31 throughout. Discarding the nonpositive contribution −2A(m) in the LLS bound gives

`G(m)/L² ≤ [1 + (2 log L + 3 + 0.62 (log L)²)/L]².`

Every positive term added to 1 decreases for L ≥ 100. The squared expression at 100 is below 1.571489083674, whereas c exceeds 1.657070899380. This establishes strictness in the entire tail under the hypotheses of Theorem 1.1.

## Reproduce

Use Python 3 with python-flint 0.9.0 and the exact input ZIP named below. The audit scripts are intended to run with Python assertions enabled.

```sh
python -m pip install python-flint==0.9.0
python check_finite.py bach-inputs.zip > finite-replay.json
python check_margins.py bach-inputs.zip > margins-replay.json
diff -u finite.json finite-replay.json
diff -u arb-paired.json margins-replay.json
```

The archive root contains `replay_bach.py`. Install python-flint 0.9.0 and SymPy 1.13.3, then run `python replay_bach.py --full` with a C++17 compiler. The program checks the entire finite table byte for byte, reruns each of the 23 Smith normal form index comparisons, and regenerates the proof table from the enclosed margins. The complete table has SHA-256 `112ba04db001786c759d3ee06f1b0dbd287de02fc896408557d0fba0ac4c2fa7`. The original intake archive has SHA-256 `5b3321e91b4b435ff6292755c5c55829542e80fa7bbceadf18694a9481f82a3b`. The public numerical inputs below suffice for the replay.

## Public input identities

The public input archive has SHA-256 e59718c792a7a617e1261ba7f2216e05015bc74c6be3c0c56ae61b5156bb656c. It repackages the original calculation code, JSON, tables and data at their original internal paths. Its manifest lists those files. The original private intake manifest also covered the initial note drafts. The two revised notes in this release carry the audit results. The finite table and interval input are byte-identical across both packages.
