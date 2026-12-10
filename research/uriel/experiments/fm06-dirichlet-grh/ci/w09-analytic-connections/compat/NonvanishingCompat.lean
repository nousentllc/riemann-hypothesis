/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Authors of the upstream module: Michael Stoll, David Loeffler, Terence Tao.
Backport from Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/NumberTheory/LSeries/Nonvanishing.lean, under Apache-2.0.
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

open Complex
namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The completed `L`-function of a Dirichlet character does not vanish for `1 ≤ re s`,
except when `χ` is trivial and `s = 1`. -/
theorem completedLFunction_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hχs : χ ≠ 1 ∨ s ≠ 1)
    (hs : 1 ≤ s.re) : completedLFunction χ s ≠ 0 :=
  fun _ ↦ LFunction_ne_zero_of_one_le_re χ hχs hs
    (by grind [zero_re, LFunction_eq_completed_div_gammaFactor])

variable {χ}

/-- Primitivity is preserved by inversion. The conductor identity is available in Mathlib 4.35. -/
theorem IsPrimitive.inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  change (χ⁻¹).conductor = N
  rw [conductor_inv]
  exact hχ

/-- The root numbers of a primitive Dirichlet character and of its inverse multiply to `1`.
-/
theorem rootNumber_mul_rootNumber_inv (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have : completedLFunction χ 2 ≠ 0 :=
    completedLFunction_ne_zero_of_one_le_re χ (by grind) (by simp)
  have : completedLFunction χ 2
      = (N : ℂ) ^ (-(3 / 2 : ℂ)) * rootNumber χ * completedLFunction χ⁻¹ (-1) := by
    convert hχ.completedLFunction_one_sub (-1) <;> norm_num
  have : completedLFunction χ⁻¹ (-1)
      = (N : ℂ) ^ (3 / 2 : ℂ) * rootNumber χ⁻¹ * completedLFunction χ 2 := by
    convert hχ.inv.completedLFunction_one_sub 2 <;> norm_num
  grind [cpow_neg]

theorem rootNumber_ne_zero (hχ : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  grind [rootNumber_mul_rootNumber_inv]

end DirichletCharacter

#print axioms DirichletCharacter.rootNumber_ne_zero
#print axioms DirichletCharacter.completedLFunction_ne_zero_of_one_le_re
