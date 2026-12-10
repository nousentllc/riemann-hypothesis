import LLS.L1.ShiftAux.Deriv

/-!
# Gamma recurrence and derivative at the W09 negative shift

The gamma recurrence transports the accepted positive-point derivative to `-a`.
The zero-index term is retained explicitly when the tail is restored. This module
has no GRH assumption because these gamma statements are unconditional.
-/
namespace FM06.W09.NegativeShift

open Complex Erdos985.Analytic Erdos985.Analytic.BoundsAux
open scoped Classical

variable {N : ℕ}

/-- The gamma argument avoids all nonpositive integers throughout the strip. -/
lemma gammaArgument_nonpole_of_strip (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hslo : -1 < s.re) (hshi : s.re < 0) :
    ∀ m : ℕ, (s + (parity χ : ℂ)) / 2 ≠ -(m : ℂ) := by
  intro m hm
  have heq : (s.re + (parity χ : ℝ)) / 2 = -(m : ℝ) := by
    simpa using congrArg Complex.re hm
  have hκ0 : (0 : ℝ) ≤ parity χ := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hκ : parity χ = 0 ∨ parity χ = 1 := by
      have := parity_le_one χ
      omega
    rcases hκ with hκ | hκ
    · rw [hκ] at heq
      norm_num at heq
      linarith
    · rw [hκ] at heq
      norm_num at heq
      linarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    linarith

/-- The digamma recurrence in the normalization used by the accepted L-series code. -/
theorem gammaLogDeriv_add_two (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : ∀ m : ℕ, (s + (parity χ : ℂ)) / 2 ≠ -(m : ℂ)) :
    gammaLogDeriv χ (s + 2) = gammaLogDeriv χ s + 1 / (s + (parity χ : ℂ)) := by
  have hrec := digamma_apply_add_one ((s + (parity χ : ℂ)) / 2) hs
  unfold gammaLogDeriv
  rw [show (s + 2 + (parity χ : ℂ)) / 2 =
    (s + (parity χ : ℂ)) / 2 + 1 by ring, hrec]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The full gamma derivative at `-a`, obtained from the accepted derivative at
`2-a > 1`. The finite head is added back before the full series is asserted. -/
theorem hasDerivAt_gammaLogDeriv_negative (χ : DirichletCharacter ℂ N)
    (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    Summable (fun k : ℕ =>
      1 / (-(a : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2) ∧
    HasDerivAt (gammaLogDeriv χ)
      (∑' k : ℕ, 1 / (-(a : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2)
      (-(a : ℂ)) := by
  let z : ℂ := -(a : ℂ)
  let f : ℕ → ℂ := fun k => 1 / (z + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2
  change Summable f ∧ HasDerivAt (gammaLogDeriv χ) (∑' k, f k) z
  have hpositive : 1 < 2 - a := by linarith
  obtain ⟨hTailSum, hTailDeriv⟩ :=
    LLS.ShiftLogAux.hasDerivAt_G χ (σ := 2 - a) hpositive
  have hcentre : ((2 - a : ℝ) : ℂ) = z + 2 := by
    dsimp [z]
    push_cast
    ring
  rw [hcentre] at hTailSum hTailDeriv
  have htail_eq : (fun k : ℕ =>
      1 / (z + 2 + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2) =
      fun k : ℕ => f (k + 1) := by
    funext k
    have hden : z + 2 + ((2 * k + parity χ : ℕ) : ℂ) =
        z + ((2 * (k + 1) + parity χ : ℕ) : ℂ) := by
      push_cast
      ring
    change 1 / (z + 2 + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2 = _
    rw [hden]
  rw [htail_eq] at hTailSum hTailDeriv
  have hsum : Summable f := (summable_nat_add_iff (f := f) 1).mp hTailSum
  have hshift : HasDerivAt (fun s : ℂ => gammaLogDeriv χ (s + 2))
      (∑' k, f (k + 1)) z := by
    convert hTailDeriv.comp z ((hasDerivAt_id z).add_const (2 : ℂ)) using 1 <;>
      first | rfl | simp only [Function.comp_apply, mul_one]
  have hzstrip : -1 < z.re ∧ z.re < 0 := by
    change -1 < -a ∧ -a < 0
    constructor <;> linarith
  have hden0 : z + (parity χ : ℂ) ≠ 0 := by
    intro hz
    have hp := gammaArgument_nonpole_of_strip χ hzstrip.1 hzstrip.2 0
    apply hp
    simp [hz]
  have hinv : HasDerivAt (fun s : ℂ => 1 / (s + (parity χ : ℂ))) (-(f 0)) z := by
    convert ((hasDerivAt_id z).add_const (parity χ : ℂ)).inv hden0 using 1
    · funext s
      simp [one_div]
    · simp [f, one_div, neg_div]
  have hopen : IsOpen {s : ℂ | -1 < s.re ∧ s.re < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : gammaLogDeriv χ =ᶠ[nhds z]
      fun s : ℂ => gammaLogDeriv χ (s + 2) - 1 / (s + (parity χ : ℂ)) := by
    filter_upwards [hopen.mem_nhds hzstrip] with s hs
    rw [gammaLogDeriv_add_two χ (gammaArgument_nonpole_of_strip χ hs.1 hs.2)]
    ring
  refine ⟨hsum, ?_⟩
  have hd := (hshift.sub hinv).congr_of_eventuallyEq hev
  convert hd using 1
  rw [hsum.tsum_eq_zero_add]
  ring

end FM06.W09.NegativeShift
