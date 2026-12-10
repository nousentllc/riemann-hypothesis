# Negative-shift proof boundary and remaining middle interfaces

Date: 10 December 2026. This is an independent source review of the prepared accepted dependencies and the follow-on candidates. Source review is distinct from compilation, named-root axiom audit, custody verification, and independent replay. At review time, the factorization, derivative, and unpairing sources remain candidates; the initial zero/gamma family module has a successful compilation receipt but its first combined root audit was skipped after a downstream identity failure.

## Review finding

No missing mathematical hypothesis was found in the negative-strip factorization or derivative architecture. Their hypotheses match the relevant analytic domains. Remaining implementation risk is ordinary elaboration of casts, partial definitions, and the generalized gamma nonpole helpers. The forthcoming compiler and root audit must resolve that risk; this review is not a kernel acceptance claim.

`W09NegativeLogDerivative.lean` correctly separates unconditional factorization from GRH-dependent zero geometry. For even characters, `-1 < Re s < 0` places `s/2` strictly between the poles at `-1` and `0` in real part. For odd characters, `Re(s+1)>0` permits the already accepted positive-half-plane gamma-factor theorem. The candidate proves `gammaFactor ≠ 0`, uses the accepted primitive, nonprincipal completed-L open-strip zero theorem to exclude completed-L zeros when `Re s < 0`, and derives `L ≠ 0` from the completed-L/gamma-factor quotient. The primitive, nonprincipal, and nonzero-modulus hypotheses remain explicit. This factorization requires no GRH hypothesis.

The own-character D derivative adds precisely `Erdos985.DirichletLNonvanishingRightOfHalf`. Its ball of radius `-σ/2`, centered at real `σ<0`, stays in the negative half-plane. Critical-line geometry gives the same Hadamard domination as the accepted positive-point argument. The proof retains the original character's zero index and analytic multiplicities. This avoids an otherwise unresolved reindexing problem: functional-equation transport alone identifies `Dχ′(-a)` with `Dχ⁻¹′(1+a)`, not directly with the desired reciprocal-square sum over χ's own zeros.

The gamma derivative transports the accepted positive-point result at `2-a` using the digamma recurrence and restores the finite zero-index head. The derivative assembly uses equality of `L'/L` and `D-G` on an open neighborhood of `-a`, rather than only equality at that point. This is the correct condition for transferring derivatives.

## Restrictions to preserve downstream

- The nonprincipal identity cannot supply a principal or zeta comparison by substituting `χ=1`; its hypothesis explicitly excludes that substitution. The principal pole contribution needs its own argument.
- The normalized powered gamma family has head `1/a²` for even parity and `x^(-1)/(1-a)²` for odd parity. Bounds for a positive shift that omit this head do not transfer to the negative shift.
- The real-cutoff identity uses `range (floor x + 1)` and `x≥1`. To recover the paper's `1≤n<x` convention, eliminate `n=0` with `Λ(0)=0`, and an integral upper endpoint with `log(1)=0`.
- Summability justifies splitting the powered families. It does not supply the explicit conductor-dependent error estimate required by a numerical cell.
- The unpaired identity still contains the logarithmic derivative and its derivative at `-a`. It does not itself establish their reflected estimates at `1+a`.
- Decimal endpoints and smoothing inputs denote exact rational numbers in the formal statement. In particular, the longer input strings must not be silently rounded.

## Exact global interface

The accepted `W09GlobalEnvelope.lean` defines `FM06.W09.Global.MiddlePremises` as twelve direct universal exclusions. It has no separate explicit-formula, smoothing, or numerical field. Every field has the type

```lean
∀ n : ℕ, Li ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ Ui →
  ¬ FM06.Obstruction.generationFails n yi
```

The exact triples are:

| Field | Li | Ui | yi |
| --- | ---: | ---: | ---: |
| `cell1` | 16.11809565095832 | 17.095055336743457 | 430 |
| `cell2` | 17.095055336743457 | 18.3639593609273 | 484 |
| `cell3` | 18.3639593609273 | 19.70783787010705 | 558 |
| `cell4` | 19.70783787010705 | 21.47053685576734 | 643 |
| `cell5` | 21.47053685576734 | 23.473546180345075 | 763 |
| `cell6` | 23.473546180345075 | 26.021830899046545 | 913 |
| `cell7` | 26.021830899046545 | 29.160643441257857 | 1122 |
| `cell8` | 29.160643441257857 | 32.98611183922858 | 1409 |
| `cell9` | 32.98611183922858 | 37.50999337381991 | 1803 |
| `cell10` | 37.50999337381991 | 43.15858408894152 | 2331 |
| `cell11` | 43.15858408894152 | 50.05375811833818 | 3086 |
| `cell12` | 50.05375811833818 | 58.04575811833818 | 4151 |

All twelve fields remain unfilled even if the unpaired explicit formula passes. The intended final bridge is a theorem constructing this exact structure from `Erdos985.DirichletLNonvanishingRightOfHalf`, with no new analytic premise left in its conclusion.

The accepted endpoint and coverage lemmas already provide the final witness and strictness transfer once these exclusions are supplied. In particular, `cellNEndpoint`, `endpointStrictTransfer`, `middleCellCover`, and `middleAssembly` should be reused rather than replaced. The separate 27-cell numerical study does not instantiate these twelve fields automatically.

## Missing implication chain after unpairing

1. **Instantiate the existing obstruction witness.** From a proposed `generationFails n yi`, apply `FM06.Obstruction.fails_iff_primitiveCost`. Derive `n>0` from the cell's positive lower logarithmic endpoint. The accepted witness gives `f≠0`, a primitive character of prime order, and `obstructionCost f yi χ ∣ n`. Install `[NeZero f]`, derive `χ≠1` from the prime order, and apply the analytic formula at conductor `f`. This is a connection to an already available algebraic theorem, not an unproved annihilator existence claim.
2. **Prove the principal/zeta comparison with the same smoothing.** It must use the exact weight `(n/x)^a log(x/n)`, the same real cutoff, and the correct principal pole/main term. The nonprincipal formula does not close this step.
3. **Derive the explicit analytic bounds.** Reflect and bound the negative logarithmic derivative and its derivative, and bound the powered zero and gamma sums by the constants used in the certificate. Mere equality or convergence of these terms is insufficient. Retain the parity-dependent gamma head.
4. **Derive the obstruction defect.** Convert annihilation at eligible primes into the exact prime-power difference between the principal weighted sum and the real part of the character weighted sum. Keep primes dividing the conductor distinct from suppressed primes outside it. Prove the phase/order estimates actually used in the numerical budget.
5. **Apply conductor saving with the correct coefficient.** The accepted `conductorLogBudget`, `conductorSaving`, and `obstructionCostLogBudget` provide the arithmetic log-budget input. Supply the particular nonnegative analytic coefficient, perform the substitution, and justify the finite prime-budget or top-k optimization used by the certificate. The existing arithmetic lemmas do not themselves prove the analytic defect bound.
6. **Bind the exact cell inputs.** Connect the report's actual real `xi` to the natural cutoff `yi` and preserve each exact smoothing parameter `ai`. Do not replace `xi` by `yi` or `yi+1` without proving that the numerical budget remains valid. The recorded twelve input strings, in cell order, are `0.46`, `0.448`, `0.432`, `0.42000000000000004`, `0.398`, `0.34`, `0.36600000000000005`, `0.34400000000000003`, `0.326`, `0.31`, `0.29200000000000004`, and `0.22`.
7. **Prove each uniform contradiction.** The final numerical inequality must hold for the entire closed interval `Li≤log n≤Ui`, every admissible primitive obstruction witness, both parities, and every remaining branch of the budget. Use that contradiction to fill each exact `celli`, then construct `MiddlePremises`.

The finite arithmetic witness and conductor log-budget are available inputs. The analytic comparison, defect inequality, and uniform certified contradiction are the principal remaining bridges.

## Inspected evidence

The exact accepted statements above were read from analytic run `48534115645`, artifact `16400267409`, recovered under `accepted/analytic/` with the verified archive SHA256 `f2144d0cb56e2f17ac1011303751d6aba5823911b4598360c0da39014bda9cf0`:

- `sources/W09GlobalEnvelope.lean`: `MiddlePremises`, endpoint transfer, middle assembly.
- `sources/FM06/PrimeOrder.lean`: `fails_iff_primeOrder` and the precise eligible-prime guard.
- `sources/FM06/InverseObstruction.lean`: `suppressed`, `obstructionCost`, and `fails_iff_primitiveCost`.
- `sources/W09ConductorSaving.lean`: the three conductor/log-budget statements.
- `sources/Erdos985/Analytic/ExplicitFormula/StepA.lean`: the unconditional open-strip zero theorem, critical-line implication, and original positive-half-plane factorization.
- `sources/Erdos985/Analytic/ExplicitFormula/StepA/GammaFactor.lean` and `sources/LLS/L1/ShiftAux/Deriv.lean`: the accepted differentiation patterns.

Candidate sources reviewed: `real-perron/factorization/W09NegativeLogDerivative.lean`, `W09NegativeZeroDerivative.lean`, `W09NegativeDerivativeAssembly.lean`, and the stated scope of `real-perron/unpairing/`. The exact smoothing strings and original twelve-cell provenance were read from the preserved continuation protocol `recovery/EXPLICIT-FORMULA-START.md`; that protocol's historical open-status sentences must not override later terminal receipts.
