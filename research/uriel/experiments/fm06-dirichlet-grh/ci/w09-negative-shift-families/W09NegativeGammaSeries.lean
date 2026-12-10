import W09NegativeGammaDerivative

/-!
# Gamma logarithmic-derivative series in the negative strip

Subtract two accepted positive-point expansions to obtain the exact tail.
Restore the zero-index term and use the gamma recurrence at the two anchors.
This is an uncompiled source candidate; it asserts no middle-cell result.
-/
namespace FM06.W09.NegativeShift

open Complex Erdos985.Analytic Erdos985.Analytic.BoundsAux
open scoped Classical

variable {N : ℕ}

/-- The full gamma series in the first negative strip, including its finite head. -/
theorem hasSum_gammaLogDeriv_negativeStrip (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hslo : -1 < s.re) (hshi : s.re < 0) :
    HasSum (fun k : ℕ =>
      1 / (2 + ((2 * k + parity χ : ℕ) : ℂ)) -
        1 / (s + ((2 * k + parity χ : ℕ) : ℂ)))
      (gammaLogDeriv χ s - gammaLogDeriv χ 2) := by
  let f : ℕ → ℂ := fun k =>
    1 / (2 + ((2 * k + parity χ : ℕ) : ℂ)) -
      1 / (s + ((2 * k + parity χ : ℕ) : ℂ))
  have hpositive : 1 < (s + 2).re := by
    simp only [add_re, re_ofNat]
    linarith
  have hfirst := Erdos985.Analytic.BoundsAux.hasSum_gammaLogDeriv χ hpositive
  have hfour := Erdos985.Analytic.BoundsAux.hasSum_gammaLogDeriv χ
    (s := (4 : ℂ)) (by norm_num)
  have htail : HasSum (fun k : ℕ => f (k + 1))
      (gammaLogDeriv χ (s + 2) - gammaLogDeriv χ 4) := by
    convert hfirst.sub hfour using 1
    · funext k
      dsimp [f]
      have hbase : (2 : ℂ) + ((2 * (k + 1) + parity χ : ℕ) : ℂ) =
          4 + ((2 * k + parity χ : ℕ) : ℂ) := by
        push_cast
        ring
      have hshift : s + ((2 * (k + 1) + parity χ : ℕ) : ℂ) =
          s + 2 + ((2 * k + parity χ : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hbase, hshift]
      ring
    · ring
  have hfull := (hasSum_nat_add_iff (f := f) 1).mp htail
  have hbase_nonpole : ∀ m : ℕ,
      ((2 : ℂ) + (parity χ : ℂ)) / 2 ≠ -(m : ℂ) := by
    intro m hm
    have heq : (2 + (parity χ : ℝ)) / 2 = -(m : ℝ) := by
      simpa using congrArg Complex.re hm
    linarith [(Nat.cast_nonneg (parity χ) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ _)]
  have hrec_s := gammaLogDeriv_add_two χ
    (gammaArgument_nonpole_of_strip χ hslo hshi)
  have hrec_two : gammaLogDeriv χ 4 =
      gammaLogDeriv χ 2 + 1 / (2 + (parity χ : ℂ)) := by
    simpa only [show (2 : ℂ) + 2 = 4 by norm_num] using
      gammaLogDeriv_add_two χ (s := 2) hbase_nonpole
  have hvalue : gammaLogDeriv χ (s + 2) - gammaLogDeriv χ 4 +
      ∑ k ∈ Finset.range 1, f k = gammaLogDeriv χ s - gammaLogDeriv χ 2 := by
    simp only [Finset.sum_range_one, f, Nat.mul_zero, Nat.zero_add]
    rw [hrec_s, hrec_two]
    ring
  rw [hvalue] at hfull
  exact hfull

/-- The gamma logarithmic-derivative expansion at the exact W09 point `-a`. -/
theorem hasSum_gammaLogDeriv_negative (χ : DirichletCharacter ℂ N)
    (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    HasSum (fun k : ℕ =>
      1 / (2 + ((2 * k + parity χ : ℕ) : ℂ)) -
        1 / (-(a : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))
      (gammaLogDeriv χ (-(a : ℂ)) - gammaLogDeriv χ 2) := by
  apply hasSum_gammaLogDeriv_negativeStrip χ
  · simp only [neg_re, ofReal_re]
    linarith
  · simp only [neg_re, ofReal_re]
    linarith

end FM06.W09.NegativeShift
