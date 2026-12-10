# W09 — Exact global assembly envelope and sharp coefficient lower witness

<!-- WAVE_A_ROUTING -->
## Terminal conditional acceptance

Job [149002763266](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48503302733/job/149002763266) passed all 27 named roots at 909b32271dc35eab708872578eb6e2b03a5e55af. The root globalSharp still takes the four exact premises. [Receipt](../Wave-A-2026-12-10/GLOBAL-KERNEL.json). The lower witness is isolated in W09CoefficientLower.lean. Its separate accepted job is 149002762651 in the same run. Its three names are included in the 27-root total. Pending markers in the original submission text below describe the earlier checkpoint.
<!-- END_WAVE_A_ROUTING -->

The actual predicate is FM06.Obstruction.generationFails n y = (Subgroup.closure (smallPrimeUnits n y) ≠ ⊤). This envelope exposes four arguments rather than declaring any axiom: FinitePremise (3..10M sharp witness); MiddlePremises (twelve fixed cutoff exclusions covering log q from log(10M+1) to 58); LLSOutside (exact prime outside a proper subgroup conclusion of LLS Theorem 1.1(1), under GRH, with q≥3000); TailArithmetic (the comparison and applicability guard). Corrected source https://arxiv.org/html/1309.3595v3#S1.SS1. Mathematical dependencies remain explicit.

The twelve middle-cell floor values were independently obtained using exact rational comparisons against the existing rigorous log3 bounds. In each cell, x=c L_lo² lies strictly between y and y+1, so p<x is equivalent to p≤y for prime integer p. The program checks both directions, not just approximate rounding; cell coverage uses the accepted W09Elementary.middleCellCover. The twelve exclusion obligations retain the explicit-formula and special-function proof gap. Their prior positive Arb margins are evidence N, not formal inputs. See CELL-RECEIPT.json and source.

The LLS bridge takes H to be the actual generated subgroup, uses a prime unit outside it, and chooses the floor of the LLS numerical bound; membership of the prime in smallPrimeUnits contradicts proper closure. The weak universal coefficient lower bound is independent of all four premises: at n=3, no eligible primes below 2 generate, since unit 2 is not the identity. Any universal weak coefficient must be at least 2/log²3. Strictness is asserted for n>3 only; a strict universal bound for all n≥3 cannot attain the optimal weak coefficient. Kernel acceptance remains pending; this is an explicit conditional theorem, not a proof of GRH or of the unformalized analytic premises.
