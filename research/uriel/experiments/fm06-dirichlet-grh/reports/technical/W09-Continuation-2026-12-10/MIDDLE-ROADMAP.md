# Remaining analytic source connections after the finite and tail studies

This note records the accepted arithmetic/LLS connections and the remaining source-level analytic work. The controlling accepted analytic study is run [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645), source `eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd`. Both jobs passed: the independent three-root conductor audit and the six-root combined audit. All 149 source modules compiled, with 147 authenticated modules reused and the conductor plus final audit compiled afresh. The first cast failure and second implicit-binder parser failure remain recorded in `accepted-48534115645/ACCEPTANCE.json`. Every target has only `propext`, `Classical.choice`, and `Quot.sound`. The finite and uniform-tail studies are tracked by the parent continuation ledger. No numerical replay is promoted to an analytic exclusion theorem.

## 1. Exact global obligations

The controlling [W09GlobalEnvelope.lean](https://github.com/nousentllc/riemann-hypothesis/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-global-envelope/W09GlobalEnvelope.lean), Git blob `4d4ffea0e4d79cc5e390f9c2d2c2096a3c0e937c`, defines twelve fields of `FM06.W09.Global.MiddlePremises`. Each is an actual nonfailure statement on a closed interval of `Real.log (n : ℝ)`.

| Cell | Left endpoint | Right endpoint | Required natural cutoff |
|---|---:|---:|---:|
| 1 | 16.11809565095832 | 17.095055336743457 | 430 |
| 2 | 17.095055336743457 | 18.3639593609273 | 484 |
| 3 | 18.3639593609273 | 19.70783787010705 | 558 |
| 4 | 19.70783787010705 | 21.47053685576734 | 643 |
| 5 | 21.47053685576734 | 23.473546180345075 | 763 |
| 6 | 23.473546180345075 | 26.021830899046545 | 913 |
| 7 | 26.021830899046545 | 29.160643441257857 | 1122 |
| 8 | 29.160643441257857 | 32.98611183922858 | 1409 |
| 9 | 32.98611183922858 | 37.50999337381991 | 1803 |
| 10 | 37.50999337381991 | 43.15858408894152 | 2331 |
| 11 | 43.15858408894152 | 50.05375811833818 | 3086 |
| 12 | 50.05375811833818 | 58.04575811833818 | 4151 |

For example, field `cell1` concludes `¬ FM06.Obstruction.generationFails n 430`. The decimal literals above are exact rational Lean inputs, copied from the interface. Existing `cell1Endpoint` through `cell12Endpoint` prove that the corresponding `sharpConstant * L₀^2` is strictly between `y` and `y+1`. `middleAssembly` consumes twelve exclusion proofs; it does not supply them. A final conditional constructor would naturally have the form `middlePremisesOfGRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : MiddlePremises`.

## 2. The LLS connection is a concrete upstream theorem application

The exact primary source is [LLS/Thm11/Main.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Thm11/Main.lean), Git blob `6ffe2bac072b32f5b876db9423fa257ba0a9f3d2`:

```lean
LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH
  (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
  LLS.LeastPrimeOutsideSubgroup
```

[LLS/Statement.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Statement.lean), blob `de04771259ed0c0c76f1db89371c06fc47a8a26a`, already uses the exact `A(q)`, `B(q)`, proper-subgroup domain, lower bound `3000 ≤ q`, and upper bound `(log q + B(q))^2` required by W09. The local bridge constructs the explicit unit witness with `ZMod.unitOfCoprime` and unfolds only the matching bound definitions.

The precise input in [Erdos985/Statement.lean](https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Statement.lean), blob `b9a4c56e32eb44513ef78bb6904c4143f7dbedab`, is:

```lean
∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0
```

This proposition stays an explicit theorem argument. A successful bridge replaces the opaque `LLSOutside` parameter by this precise nonvanishing hypothesis. It does not prove GRH. The native upstream version targets Lean4.36; the present acceptance study compiles its source cone against the same Lean4.35 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` environment as the local finite work.

The recovered source inventory has 139 exact upstream modules: 51 LLS, 41 Erdos985, 1 Ankeny, 10 Robin, and 36 Vendor.PNT modules. Ninety-eight match prior accepted source pins; forty-one extend that prior consumer cone. Fourteen applicable historical compatibility patches are exact-hash checked. The final six-root kernel audit passed after this exact reconstruction; the source identities and accepted receipt remain distinct evidence layers.

## 3. Generation failure and primitive descent already have substantive proofs

The reusable local [PrimeOrder.lean](https://github.com/nousentllc/riemann-hypothesis/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/bach-huelsbergen/versions/w04-w06/lean/FM06/PrimeOrder.lean), blob `f19a2a29c33c3f1777dffc845160b2ad263919c4`, supplies the prime-order annihilator and `fails_iff_primeOrder` connection. Its accepted API repair makes the subgroup argument to `Subgroup.closure_le.mpr` explicit.

[InverseObstruction.lean](https://github.com/nousentllc/riemann-hypothesis/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/bach-huelsbergen/versions/w04-w06/lean/FM06/InverseObstruction.lean), blob `c74dead9f802522ede3057360e97c516d8880308`, proves:

```lean
generationFails n y ↔
  ∃ (f ℓ : ℕ) (χ : DirichletCharacter ℂ f),
    f ≠ 0 ∧ ℓ.Prime ∧ χ.IsPrimitive ∧ orderOf χ = ℓ ∧
      obstructionCost f y χ ∣ n
```

Its `cost_iff_trivial_on_eligible` supplies `χ p = 1` for each eligible prime `p ≤ y` coprime to `n`. Primitive descent and preservation of exact prime order are already in this proof. Nonprincipality follows from `ℓ.Prime` and `orderOf χ = ℓ`. Repackaging these facts would improve the analytic interface but would not discharge a new analytic premise.

The new conductor roots go a step further: from distinct primes in a finite set `s`, with `p ∣ n` and `¬ p ∣ f`, they prove

`log f + ∑ p ∈ s, log p ≤ log n`,

and, for any nonnegative real `c`,

`c * log f ≤ c * log n - ∑ p ∈ s, c * log p`.

The generic set is important: it applies to the paper's full set `Q = {p < x : p ∣ n and p ∤ f}`, not only to the subset of primes whose character values differ from one. The third root applies the same budget to `obstructionCost` itself. These are elementary arithmetic connections. They contain no explicit formula, GRH input, phase estimate, or cell exclusion.

## 4. The genuine analytic obstruction is a shifted kernel and a real cutoff

The reviewed [W09 paper source](https://github.com/nousentllc/riemann-hypothesis/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.1-w09/packet/source/w09.tex), blob `dff1649f7048c4c9ba8bf30abbfe72fa9b838e34`, uses

\[
S_\chi(x)=\sum_{n<x}\Lambda(n)\chi(n)(n/x)^a\log(x/n),
\qquad x>1,\quad 0<a<1.
\]

The Mellin kernel is `x^s / (s+a)^2`, with a double pole at `-a`. Its exact identity includes multiplicities of nontrivial zeros, parity-specific trivial zeros, and `Dχ'(-a) + log(x) Dχ(-a)`. The reflection step evaluates the character or its inverse at `1+a`, and its derivative signs are material to the budget. A formal treatment must also preserve the normalization for complex characters; same-character conjugate pairing is not available in general.

There are close, useful upstream foundations, but their current types do not give this identity directly:

| Existing primary source | Exact usable result | Remaining mismatch |
|---|---|---|
| [LLS/Analytic/Log/Identity.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Log/Identity.lean) | `LLS.LogAux.log_explicit_formula` | Natural `x`; unshifted log kernel, with zero terms `(x^ρ - 1)/ρ^2` |
| [LLS/L1/ShiftAux/Identity.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/L1/ShiftAux/Identity.lean) | `LLS.ShiftLogAux.shifted_identity` | Natural `x`; weight `n^(-σ)`; requires `1 < σ` |
| [LLS/L1/Shift.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/L1/Shift.lean) | `LLS.shifted_log_bound` | Same positive-shift domain; its numerical bound is not the W09 budget |
| [LLS/Analytic/Log/Perron.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Log/Perron.lean) | `LLS.LogAux.perron_log_weighted` | Natural cutoff `N`; coefficients require an absolute-summability condition |
| [LLS/L1/ShiftAux/Deriv.lean](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/L1/ShiftAux/Deriv.lean) | `hasDerivAt_D`, `deriv_logDeriv_L` | GRH and primitive nonprincipal character; currently at real `σ > 1` |
| [Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean](https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean) | `logDeriv_functional_equation` | Completed-function identity still needs translation to the exact uncompleted derivative and gamma terms |

To obtain the W09 weight from the shifted identity, one would set the upstream shift parameter to `-a` and multiply by `x^(-a)`. That substitution violates its hypothesis `1 < σ`. It is not a valid adapter. A serious next proof project is to establish the appropriate negative-shift identity, including convergence, nonzero denominators and reflection, and to generalize the real cutoff. For `0<a<1`, the associated Dirichlet-series exponent on the original vertical line remains greater than one, which makes this a plausible extension; the proof obligations still need to be discharged individually.

The natural-vs-real cutoff can be handled by a real-cutoff Perron formulation and a finite sum over `n < x`, or by a carefully proved interpolation/floor reformulation. Merely replacing `x` by its floor changes the weights and cannot be justified by the endpoint theorem alone. The accepted endpoints do suffice for the narrower statement that every prime `p<x` satisfies `p≤y` when `y<x<y+1`.

## 5. Minimal honest sequence to a twelve-cell constructor

1. **Use the accepted arithmetic and LLS roots.** Exact theorem type readbacks and transitive axiom lists passed in run 48534115645. Keep the GRH proposition explicit when composing the global theorem.
2. **Connect the primitive obstruction to the real cutoff.** Use the existing descent theorem, nonprincipality, and the certified endpoint interval. This is a small interface proof, with no cell closure claimed.
3. **Prove the W09 smoothed explicit formula and reflected derivative estimate.** Define the exact weighted sum and zero multiplicities, establish summability, and match the constants and signs in the paper. Reuse the upstream Perron/Hadamard/functional-equation components above.
4. **Prove the exceptional-prime decomposition.** Define disjoint conductor and outside-conductor sets `F` and `Q`; show eligible primes contribute zero; show each coefficient is nonnegative; bound the actual character phase contribution. Combine this with the new weighted conductor budget.
5. **Formalize the finite selection budget and certified enclosures.** Prove the primorial bound on `ω(n)`, the top-k subset-sum bound, and exact upper/lower inequalities for the analytic functions at each pinned cell input. Numerical reproducibility alone does not create these Lean inequalities.
6. **Derive the contradiction for both parities in each of the twelve controlling cells.** Only then build `MiddlePremises` and use `middleAssembly`. The paired estimate already covers both parities, so the quadratic odd-character refinement is optional for this controlling architecture.

The optional odd-parity lemma is mathematically small: evaluation at `-1` has order two, that order divides the prime order `ℓ` of the character, hence `ℓ=2`. It can later support the quadratic-only phase bound. It must not be substituted into the unrestricted angular supremum; the corrected W09 report explicitly retains that distinction.

The 27-cell Wave C receipt remains a separately accepted numerical and elementary-endpoint preparation. It neither establishes the shifted explicit formula nor proves the twelve controlling exclusions. An alternate 27-cell global route would also need its own complete finite/frontier and analytic interface proof.

## Acceptance boundary

The bridge study does not add an axiom, import a GRH provider, alter the target statements, or weaken the audit. A failed elaboration can print placeholder dependencies such as `sorryAx`; that diagnostic is evidence of rejection, never an accepted theorem. Source hashes and reconstructed archives establish provenance. Compiler success and the transitive axiom audit establish acceptance in the chosen Lean environment. Independent proof-byte replay is a separate downstream check.
