# W09 formal integration map: exact reusable APIs and remaining constructions

Audit date: 10 December 2026 (America/Detroit). Read-only source inspection after the bounded integer and real aggregation proofs were accepted and independently replayed. This audit did not compile, export, install dependencies, or modify those proofs.

## Finding

The missing formal term remains `Erdos985.DirichletLNonvanishingRightOfHalf → FM06.W09.Global.MiddlePremises`. No constructor of the twelve fields was found in the accepted source packet or the specifically inspected upstream modules. The new classical derivation and directed certificates supply the mathematical argument; they do not themselves supply this Lean term.

The remaining implementation is narrower than a fresh development of every analytic and arithmetic ingredient:

- The primitive obstruction witness, conductor saving, exact cutoff brackets, and two quadratic phase inequalities already have named theorem APIs.
- A general logarithmic-derivative functional equation and a function-level conjugation identity already exist upstream. Their specialization and derivative adapters are missing; the functional equation itself need not be rebuilt.
- The own-character zero normalization at general real `σ > 1` can be obtained from existing Hadamard differences and the existing `Z2_eq_two` normalization at one. This avoids redoing the classical note's choice of a nonzero point on the critical line.
- The accepted integer comparisons and five finite real aggregation lemmas still need a real interpretation of the literal certificates. Passing their integer gate is not a substitute for that interpretation.

The main substantive Lean work is the principal weighted comparison, its quantitative assembly with the nonprincipal identity, and soundness of the real numerical bounds. The other missing components are precise finite-set, cardinality, scaling, and specialization adapters.

## 1. Pins, evidence, and target

The controlling research snapshot is `nousentllc/riemann-hypothesis` at `c5ae4447953ae134066a84fc8ae36ff696061cf8`. Accepted source/readback evidence is preserved in [the W09 evidence directory](../accepted-inputs/w09/evidence/), particularly [STATEMENT-REVIEW.json](../accepted-inputs/w09/evidence/accepted-c5ae/STATEMENT-REVIEW.json), [INTERFACE-INPUT-READBACK.json](../accepted-inputs/w09/evidence/accepted-c5ae/interfaces/INTERFACE-INPUT-READBACK.json), and [SOURCE-PROVENANCE.json](../accepted-inputs/w09/evidence/SOURCE-PROVENANCE.json). Old source comments saying “candidate” are not used to override later acceptance receipts.

The public API inspection additionally read `senamakel/lls-grh` at `649ccd812871bba1c41e7a9783ac267d4bdce574`. Its manifest points to `senamakel/erdos-985` at `9538edb73dc72c8fdc04b4e0df076c8930ee2fba`; the functional-equation source below was read at that exact pin. Those extra inspections establish source-level contracts, not a new acceptance claim. The upstream LLS manifest names a different Mathlib revision from the accepted W09 environment. A future integrated build must retain the actual accepted Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` setup and its recorded overrides, or explicitly validate a changed environment.

Write `P` for the exact predicate quantified over every nonzero modulus, every Dirichlet character, and every complex `s` with `1/2 < s.re`, excluding the principal pole by `(χ ≠ 1 ∨ s ≠ 1)`, and concluding `LFunction χ s ≠ 0`. This audit does not prove `P` or replace it with an external provider.

Each field of [W09GlobalEnvelope.lean](../accepted-inputs/w09/evidence/accepted-c5ae/interfaces/W09GlobalEnvelope.lean) is exactly

```text
∀ n : ℕ, Li ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ Ui →
  ¬ FM06.Obstruction.generationFails n yi.
```

There are twelve closed cells, with cutoffs `(430, 484, 558, 643, 763, 913, 1122, 1409, 1803, 2331, 3086, 4151)`. Their exact rational endpoints and smoothing inputs are in [middle-exact-inputs.csv](../accepted-inputs/w09/evidence/middle-exact-inputs.csv); rounded display values must not replace the literal inputs. The actual cutoff in every analytic weight is the fixed real number `xi = 2 Li² / (log 3)²`, throughout the entire corresponding cell.

## 2. Arithmetic and endpoint APIs already available

| Existing declaration | Exact useful input and output | Remaining application work |
|---|---|---|
| `FM06.Obstruction.fails_iff_primitiveCost` in [InverseObstruction.lean][inverse] | For `n,y : ℕ` with `[NeZero n]`, failure is equivalent to `∃ f ℓ χ, f ≠ 0 ∧ ℓ.Prime ∧ χ.IsPrimitive ∧ orderOf χ = ℓ ∧ obstructionCost f y χ ∣ n`. | Derive `n ≠ 0` from the positive lower logarithmic endpoint; derive `χ ≠ 1` from prime order and install `[NeZero f]`. The primitive witness and its cost divisibility do not need another annihilator argument. |
| `FM06.Obstruction.mem_suppressed_iff`, `cost_product_dvd_iff`, `cost_iff_trivial_on_eligible` in the same file | `suppressed f y χ` is precisely the prime set with `p ≤ y`, `χ(p) ≠ 0`, and `χ(p) ≠ 1`. The cost divisibility yields `f ∣ n` and divisibility of every suppressed prime; the eligible-prime statement gives character value one. | Build the charged finite sets, prove their disjointness and inclusion, and match integer cutoff membership to `p < xi`. |
| `FM06.W09.MiddleArithmetic.conductorLogBudget`, `conductorSaving`, `obstructionCostLogBudget` in [W09ConductorSaving.lean](../accepted-inputs/w09/evidence/accepted-c5ae/interfaces/W09ConductorSaving.lean) | For positive `f,n`, `f ∣ n`, and distinct primes dividing `n` but not `f`, obtain `log f + Σ log p ≤ log n`; multiplication by any `c ≥ 0` gives the weighted saving. The cost-specific version consumes `obstructionCost f y χ ∣ n` directly. | Prove nonnegativity of the derived coefficient `cf = sqrt(x)/(2(a+1/2)) + x^(−a) log x`, then specialize. There is no analytic bound hidden in this API. |
| `FM06.W09.Global.cell1Endpoint` … `cell12Endpoint`, `floorEndpoint`, `endpointStrictTransfer` in W09GlobalEnvelope | Each exact cell supplies `yi < xi ∧ xi < yi+1`; endpoint transfer gives `yi < sharpBound n` from `Li ≤ log n`. | Prove `Nat.floor xi = yi` and the natural-prime equivalence `p < xi ↔ p ≤ yi`. The analytic sum can alternatively use `perron_log_weighted_real_of_bracket` directly. Never substitute `yi` for `xi` inside the weight. |
| `FM06.W09.pairEndpoint`, `pairVertex` in [W09Elementary.lean][elementary] | For `0 ≤ b`, `4b ≤ a`, and `−1 ≤ u ≤ 1`, the first bounds `a(1−u)+2b(1−u²)` by `2a`. For `b > 0`, the second bounds it by `a+2b+a²/(8b)` for every real `u`. | Apply with `a=Cp,1`, `b=Cp,2`, `u=Re χ(p)`; establish the unit-circle and square-real-part identities, coefficient positivity, and the bound on the remaining absolutely convergent powers. |
| `FM06.W09.atanhEnclosure`, `log3Bounds` in W09Elementary | The first encloses `log((1+x)/(1−x))` for `0 ≤ x < 1` using its explicit rational sum and tail. The second supplies the rational `log 3` bracket used by the accepted endpoints. | Bind the actual directed certificate intervals. The existing two-sided atanh tail is coarser than the numerical checker's positive one-sided remainder with its extra odd denominator; the statements cannot be identified without another proof or a sufficiently precise new instantiation. |

There is a useful set-definition choice. The classical note uses all small primes dividing `n` but not `f` as `Q`; the existing `suppressed` definition further requires `χ(p) ≠ 1`. These sets are not definitionally equal. Either use the larger classical `Q` with `conductorSaving`, or use the smaller existing suppressed set and prove the zero deviation of the removed primes. Both approaches preserve the exact target, but the adapter must say which it uses.

## 3. Analytic reuse and the actual new comparison

### 3.1 Accepted nonprincipal identity

`FM06.W09.NegativeShift.normalizedUnpairedNegativeShiftIdentity`, preserved in [W09NormalizedUnpairedIdentity.lean](../accepted-inputs/w09/evidence/accepted-c5ae/source-checkpoint/W09NormalizedUnpairedIdentity.lean), has the required real cutoff and smoothing domain. Its hypotheses are `P`, a primitive nonprincipal `χ` of nonzero modulus, `x ≥ 1`, and `0 < a < 1/2`. Its output includes summability of the own-character zero family and the full gamma family, and the identity

\[
S_\chi(x,a)=-Z_\chi(x,a)-T_\kappa(x,a)
-x^{-a}\{H_\chi(-a)\log x+H'_\chi(-a)\},
\]

where here `Hχ = Lχ′/Lχ`. The accepted derivative-assembly roots and negative-strip factorization already justify the derivative in this identity. They should be imported, not reproved. In particular, the even gamma head is present.

`FM06.W09.RealPerron.perron_log_weighted_real_of_bracket` is the reusable kernel theorem for a real `x > 0`, a sequence with `Σ ‖a(n)‖/n²` summable, and an integer bracket `N ≤ x < N+1`. Its unrestricted floor variant is `perron_log_weighted_real`. Neither theorem alone supplies the zeta pole and principal residues.

The principal comparison required by the present numerical certificate is still a new formal construction: the same weighted sum must have main term `x/(1+a)²`, nontrivial-zero term, trivial zeros starting at `−2`, and the kernel contribution at `−a`. The inspected upstream `LLS.psiLog_ge` in [Analytic/Principal.lean][principal] uses integer `x` and the unshifted logarithmic weight; `LLS.l1Sum1_le` and `LLS.Sharp.P2sum_le_sharp` use other logarithmic/Cesàro weights. None is a direct instance of this principal identity. Substituting one would require a fresh quantitative derivation and compatible certificates.

### 3.2 Reflection and normalization: substantially reusable

The notational distinction matters: [`LLS.D`][defs] is the logarithmic derivative of Mathlib's completed function, whose definition omits the conductor factor. The classical note's `Dχ` denotes the logarithmic derivative of the uncompleted `L`-function. They are not interchangeable. Call them `Dcomp` and `H` while writing the adapters.

The exact upstream theorem [`Erdos985.Analytic.ZeroSumAux.logDeriv_functional_equation`][fe] assumes primitive nonprincipal `χ` and `completedLFunction χ⁻¹ s ≠ 0`, and proves

\[
-D_{\rm comp,\chi}(1-s)=\log f+D_{\rm comp,\chi^{-1}}(s).
\]

At `s=1+a`, this already has the reflection location needed. [`LLS.Sharp.AssemblyAux.LFunction_inv_eq_conj`][conj] proves the function-level conjugation identity for nonprincipal `χ`, and `gammaLogDeriv_inv` identifies the inverse character's gamma factor. The missing term is the analytic specialization: combine negative- and positive-strip factorization, differentiate the reflection equality on a neighborhood, and project to real parts. The second derivative's sign and both gamma terms must survive the conversion. The existing `re_logDeriv_LFunction_inv` and `re_D_inv_one` specialize at one; they do not by themselves discharge the needed assertion at `1+a`.

A shorter general-`σ` own-character normalization can reuse [`LLS.Z2_eq`][zerosum], [`LLS.Sharp.AssemblyAux.Z2_eq_two`][shift], and the existing `hadamard_logDeriv` differences at `σ` and `1`. Under `P`, critical-line geometry gives

\[
\sum_\rho m_\rho\Re\frac1{1-\rho}=\tfrac12 Z_2(\chi),
\qquad Z_2(\chi)=\log f+2\Re D_{\rm comp,\chi}(1).
\]

Subtracting the two Hadamard evaluations consequently gives

\[
\sum_\rho m_\rho\Re\frac1{\sigma-\rho}
=\Re D_{\rm comp,\chi}(\sigma)+\tfrac12\log f.
\]

This is a proposed derivation using existing source APIs, not a compiled new theorem. It needs the summability and real-part transport proof; `LLS.ShiftAux.summable_Z2` supplies the reciprocal-square summability, and `LLS.ShiftLogAux.hasDerivAt_D` supplies the derivative at `σ > 1`. It preserves the original character's zero multiset and does not assume it is conjugation invariant. Factoring `Dcomp = H + gammaLogDeriv` gives the desired own-character expression. The corresponding principal/zeta normalization must also be supplied with its polynomial completion factors.

### 3.3 New universal analytic defect inequality

The remaining analytic target is the real inequality proved classically in [ANALYTIC-CLOSURE.md](../analytic/ANALYTIC-CLOSURE.md), equations (9)–(12), for every primitive obstruction:

\[
\frac{x}{(1+a)^2}\le B_\kappa+c_f\log n+
\sum_{p\in J}\max\{F_p,V_p-c_f\log p\},
\qquad J\subseteq\{p<x:p\text{ prime}\}.
\]

The formal construction must include the Euler-series rearrangement, positivity, and the phase estimate. Terms at `p ≥ x` are already relaxed into the baseline; the residual is nonnegative and subtracted. There is no additional omitted-prime cost tail to assume. For a small prime, all positive-exponent Euler/derivative terms remain, including powers at or above `x`; only the smoothing term truncates. These distinctions determine the actual expression that the certificates must enclose.

## 4. Exact real interpretation still needed

The new [W09ThresholdEnvelope.lean](../formal/mathlib/W09ThresholdEnvelope.lean) exposes every remaining input. `conductor_defect_le_threshold` requires disjoint finite conductor/suppressed sets, the saving inequality, inclusion in a finite universe, a cardinality bound, a nonnegative threshold, and a pointwise upper bound on the real maximum cost. `no_obstruction_of_strict_threshold` additionally consumes the analytic lower bound and a strict real threshold inequality. All five roots were accepted and independently replayed; none supplies these hypotheses.

For cell `i`, let `D=10^12`, and let `u_p`, `t`, `A`, and `lκ` be the literal natural upper-cost, threshold, aggregate, and parity-specific lower integers. The minimum remaining interpretation consists of the following concrete statements.

| Adapter | Required content and exact connection |
|---|---|
| Prime universe | Convert the row-label list to `U={p ≤ yi : p.Prime}` and prove no duplication, complete enumeration, and primality. Core `Valid` proves a row count, not these properties. The cutoff adapter from Section 2 identifies this set with the analytic `p < xi` universe. |
| Cardinality | Show every prime in `J` divides positive `n`; distinct prime divisors then force the product of the first `card J` primes to be at most `n`. Interpret the certificate's `log P(k+1) > Ui` to conclude `card J ≤ k`. The required `k` values are `(8,8,9,9,10,10,11,12,14,15,17,19)`. The inspected API set does not already expose this exact cell adapter. |
| Cost soundness | Prove `max(Fp,Vp−cf log p) ≤ (u_p:ℝ)/D` for every prime row. This needs soundness of the actual dyadic log, exponential, Euler/gamma series and remainder calculations, including branch conditions and reciprocal denominator signs. The independent Python and Arb checks are evidence, not Lean real inequalities. |
| Parity lower bound | For each parity, prove `(lκ:ℝ)/D ≤ xi/(1+a)²−Bκ−cf Ui`. The directed interval code already computes this enclosure. Its interpretation and safe inequality direction remain to be proved in Lean. With `cf ≥ 0` and `log n ≤ Ui`, the same lower bound is valid uniformly throughout the cell. |
| Integer-to-real aggregate | Prove `(A:ℝ)/D = (k:ℝ)(t/D) + Σp∈U max(0,u_p/D−t/D)`. This needs the row-list/Finset correspondence and the cast identity turning truncated natural subtraction into a real maximum. Positivity of `D` is already `FM06.W09.IntegerCertificate.scale_positive`. |
| Strict contradiction | `FM06.W09.IntegerCertificate.allCellsValid` gives `A < lEven` and `A < lOdd` for every cell. Cast and divide by positive `D`, combine the previous two rows, and apply the real threshold theorem to the analytic obstruction. This final application is still absent. |

The [core certificate type](../formal/lean/W09IntegerCertificate/Common.lean) deliberately asserts only row lengths, the threshold sum, strict integer comparisons, and the gap equalities. Its empty axiom list does not expand those propositions. In particular, certificate fields containing an exact dyadic numerator are still data until an interpretation theorem connects them to `Real.log`, `Real.rpow`, and the analytic series.

## 5. Minimal construction order and final reuse

The two substantial streams can proceed independently: first, the principal/nonprincipal real defect theorem using the existing reflection and normalization APIs; second, certificate soundness plus the finite-set/cardinality/scaling adapters. They meet at the six-row interface above. After the generic implication is established, instantiate the twelve exact data records to fill `MiddlePremises.cell1` through `cell12`; no stronger quantitative conjecture or optional quadratic refinement is needed.

The accepted consumer is already present in [W14WaveBGRHGlobal.lean](../accepted-inputs/w09/evidence/accepted-c5ae/global/W14WaveBGRHGlobal.lean): `FM06.WaveB.GRHComposition.globalSharp hm hGRH n hn` supplies `SharpWitness n` for `n ≥ 3`. The related `globalSharpEquality`, `globalStrict`, and `weakUniversalIffCoefficient` consume the same two explicit premises. Their finite input is already `FM06.WaveB.finitePremise`; the tail adapter already has `tailArithmetic`; and `FM06.W09.LLSAdapter.llsOutsideOfGRH` supplies the large-modulus analytic interface from `P`. Thus completing the middle term would close this hypothesis chain without changing the accepted global target. It would not retrospectively constitute independent replay of all imported analytic or ten-million finite proof bytes.

This inspection changes the implementation estimate, not the open/closed status. The normalizations, set semantics, and real certificate interpretation above are the concrete places where the final Lean construction must be completed. No new compilation result, axiom, admitted proof, or weakened target is asserted by this map.

## Source links for the additional API inspection

The links below are pinned. Git blob identifiers are SHA-1 object identifiers, not file SHA-256 digests.

| Source | Git blob |
|---|---|
| [FM06/InverseObstruction.lean][inverse] | `c74dead9f802522ede3057360e97c516d8880308` |
| [W09Elementary.lean][elementary] | `dda25cc3e48e16226ce67c4bb0b9ebd00204cf86` |
| [LLS/Defs.lean][defs] | `faf2641a583b37b987678dae53b12ef36fd8b413` |
| [LLS/Analytic/Principal.lean][principal] | `0635be4c045b07977f0ce9129c11c387852c0f41` |
| [LLS/Analytic/ZeroSum.lean][zerosum] | `ccf58aab74b2c91178f2df657c4d6278f545a4cb` |
| [LLS/Sharp/AssemblyAux/Conj.lean][conj] | `ced45905ef79dc01b5da3e4686bec1fa646a2b66` |
| [LLS/Sharp/AssemblyAux/Shift.lean][shift] | `c4b60855ac3ee7ccc1256e5766f2bbc73711b84a` |
| [Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean][fe] | `f21ebee6c157f5047be2dde9c80bddb91029e7ea` |

[inverse]: https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/bach-huelsbergen/versions/w04-w06/lean/FM06/InverseObstruction.lean
[elementary]: https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-analytic-connections/W09Elementary.lean
[defs]: https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Defs.lean
[principal]: https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Principal.lean
[zerosum]: https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/ZeroSum.lean
[conj]: https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Sharp/AssemblyAux/Conj.lean
[shift]: https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Sharp/AssemblyAux/Shift.lean
[fe]: https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean
