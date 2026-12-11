# Claim-to-source map and exact assurance boundary

Date: 10 December 2026, America/Detroit. Internal AI-assisted mathematical derivation and source review; no external referee claim.

## Accepted starting inputs

The selected public research state is commit c5ae4447953ae134066a84fc8ae36ff696061cf8. The unchanged source manifest in the prior W09 packet supplies exact URLs and content hashes.

| Input | Exact scope | Primary source |
|---|---|---|
| Normalized nonprincipal identity | Positive modulus; primitive nonprincipal character; precise P; x≥1; 0<a<1/2; original completed-function zeros with analytic multiplicity; full gamma family | W09NormalizedUnpairedIdentity.lean, theorem normalizedUnpairedNegativeShiftIdentity, lines 27–42 |
| Twelve target exclusions | Every natural modulus n in each exact closed logarithmic cell; conclusion ¬generationFails n y_i | W09GlobalEnvelope.lean, structure MiddlePremises, lines 20–32 |
| Existing global composition | MiddlePremises plus precise P imply a sharp natural witness; strict witness for n>3; equality statement is for the supplied witness | W14WaveBGRHGlobal.lean, globalSharp/globalSharpEquality/globalStrict, lines 10–23; accepted kernel.log readbacks |
| Classical entire completions and products | Primitive nonprincipal Dirichlet completed functions and the entire zeta completion, functional equations, order-one Hadamard products | Lamzouri–Li–Soundararajan, corrected preprint v3, §2, equations (2.1)–(2.4) |
| Local zeta zero count | O(log T) zeros in each bounded-width height interval, with multiplicities | Hasanalizade–Shen–Wong, Corollary 1.2, equation (1.5), implies it by subtraction of the explicit Riemann–von Mangoldt estimate |

Public source URLs:

- [Normalized identity](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/source-checkpoint/W09NormalizedUnpairedIdentity.lean)
- [Literal twelve-field interface](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/interfaces/W09GlobalEnvelope.lean)
- [Accepted finite–tail–GRH composition](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/evidence/grh-instrumented-accepted/selected/W14WaveBGRHGlobal.lean)
- [LLS §2](https://arxiv.org/html/1309.3595v3#S2)
- [Hasanalizade–Shen–Wong, primary paper](https://arxiv.org/pdf/2107.06506)

Normalized identity SHA256: 55703f283d3afd3c276f42d720f9a14be3ee83cd184c57538d181a8008245ecd.

Middle interface SHA256: 8d7c0d7bffe160825aab40cae2a708c0230f64ca5534dc4de67983b0c48aed4b.

Global composition source SHA256: 82b1f50b74b0a27b43dbe68834081182a3949c08a108d422f32d775f98dae54e.

## New claims and their proof dependencies

| New claim | Exact hypotheses | Proof and check |
|---|---|---|
| Principal smoothed identity | RH for zeta, x>1, 0<a<1/2 | Lemma 1; Mellin inversion, principal residue at 1, full trivial family beginning at 2, local zero-count contour limits; residue algebra independently checked |
| Own-complex-character normalization | Primitive nonprincipal χ of positive conductor, P, real σ>1 | Lemma 2; entire product and own-function functional symmetry at a nonzero critical-line point; no false within-character conjugate pairing |
| Quantitative zero-sum bound | Same P; σ=1+a; x>1 | Absolute termwise estimate against positive real reciprocal sum, with original multiplicities and no extra pairing factor |
| Reflected derivative comparison | Primitive nonprincipal χ, 0<a<1/2, σ=1+a | Functional equation differentiated in its complex argument; conjugate Euler values at real σ; exact signs checked symbolically |
| Exact all-prime decomposition | x>1, 0<a<1/2; character values of modulus at most one | Lemma 3; every large-prime Euler term is in the baseline, with nonnegative subtracted residual; every small-prime power retained |
| Obstruction and conductor budget | m≥2; failure of eligible-prime generation; primitive conductor f divides m | Lemma 4 and §6; finite abelian separation, CRT surjectivity, disjoint conductor/nonconductor prime sets, product divisibility |
| All-angle phase majorant | C1≥0 and C2>0 | Lemma 5; exact endpoint factor and vertex square identities; same paired bound in both parities |
| Finite threshold bound | J⊆U finite; card J≤k; τ≥0; u_p≥b_p | Lemma 6; pointwise positive-part bound and enlargement of a nonnegative finite sum |
| Uniform exact cell exclusion | P; exact positive endpoints; 0<a<1/2; y≥1 and y<x<y+1; certified primorial/prime-cost/baseline bounds; both margins positive | Theorem 7; finite exceptional set, prime-factor count, analytic comparison and strict contradiction for an arbitrary modulus in the closed cell |
| All twelve literal fields | Exact original decimal strings and natural cutoffs, all 24 new strict margins | Directed-integer certificate plus independent binding to the pinned literal source; elementary numerical remainder proofs and separate Arb audit |

The middle claim is therefore P → MiddlePremises at the conventional computer-assisted mathematical level. The desired exclusion inequality is derived rather than assumed.

## Checks actually performed

1. Eleven exact SymPy identities test the kernel residue, pole/zero signs, reflected derivative sign, conductor coefficient, baseline cancellation, large-prime residual, paired quadratic bounds and even gamma cancellation. This is algebra, not a proof of analytic continuation.
2. The independent standard-library binding checker uses only integers and rational arithmetic. It checks all exact source strings and hashes, complete prime universes, each finite threshold sum and every lower margin. Its logarithm calculation is separate from both numerical backends and uses a positive atanh series with an explicit geometric remainder.
3. Each prime's recorded paired majorant and saving combination is checked using rational interval endpoints; all powers beyond the smoothing cutoff remain in the supplied F/C1/C2 values.
4. The numerical agent supplied exact dyadic enclosures, an independent 384-bit Arb comparison and adversarial analytic review. These have separate receipts and reports in the sibling numerical directory.
5. The handwritten generic theorem was tightened during independent review to require x>1 explicitly through y≥1, to exclude m=0 and m=1 before finite-group reduction, and to specify k as a nonnegative integer. These corrections do not change any of the twelve actual inputs.

## What remains uninstantiated formally

The existing accepted kernel composition still consumes a value of MiddlePremises. The new classical proof does not itself construct that Lean value. Its formal realization must connect the principal formula, own-character normalization, all-prime estimate and sound transcendental interval bounds to the quantified exclusions. New kernel-accepted finite margin arithmetic and generic threshold lemmas, if included by the coordinator, establish only their stated finite or generic propositions.

No additional desired analytic inequality is left as a classical premise, and no axiom or admitted result was inserted. P remains the ordinary unproved ERH assumption. An external human review would provide additional scrutiny; it is not substituted for a missing mathematical lemma in the stated proof.
