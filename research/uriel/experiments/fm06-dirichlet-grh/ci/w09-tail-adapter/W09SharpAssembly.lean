import W09TailAdapter

/-! Equality, strictness, and optimal coefficient consequences of the current
global interface. Finite and analytic hypotheses remain visible in each
global result. The lower obstruction at modulus three is unconditional. -/
namespace FM06.W09.SharpAssembly
open FM06.Obstruction FM06.W09

/-- Any sharp witness at an admissible modulus attains the real bound exactly
at modulus three. This does not define a least generating cutoff. -/
theorem sharpWitnessEquality (n : ℕ) (hn : 3 ≤ n)
    (h : Global.SharpWitness n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) ≤ sharpBound n ∧
      ((y : ℝ) = sharpBound n ↔ n = 3) := by
  obtain ⟨y, hgen, hbound, hstrict⟩ := h
  refine ⟨y, hgen, hbound, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hgt : 3 < n := by omega
    exact (ne_of_lt (hstrict hgt)) heq
  · intro hn3
    subst n
    rw [sharpAtThree] at hbound ⊢
    have hge : 2 ≤ y := by
      by_contra hlt
      exact hgen (Global.belowTwoFails y (by omega))
    have hgeReal : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hge
    exact le_antisymm hbound hgeReal

/-- Conditional global equality statement with the arithmetic tail discharged. -/
theorem globalSharpEquality (hf : Global.FinitePremise)
    (hm : Global.MiddlePremises) (hLLS : Global.LLSOutside)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) ≤ sharpBound n ∧
      ((y : ℝ) = sharpBound n ↔ n = 3) :=
  sharpWitnessEquality n hn (TailAdapter.globalSharp hf hm hLLS n hn)

/-- Strictness at every modulus greater than three. -/
theorem globalStrict (hf : Global.FinitePremise) (hm : Global.MiddlePremises)
    (hLLS : Global.LLSOutside) (n : ℕ) (hn : 3 < n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) < sharpBound n := by
  obtain ⟨y, hgen, _, hstrict⟩ :=
    TailAdapter.globalSharp hf hm hLLS n (by omega)
  exact ⟨y, hgen, hstrict hn⟩

/-- The weak universal coefficients are precisely those at least the sharp
constant. The lower direction is the previously proved modulus-three result. -/
theorem weakUniversalIffCoefficient (hf : Global.FinitePremise)
    (hm : Global.MiddlePremises) (hLLS : Global.LLSOutside) (c : ℝ) :
    Global.WeakUniversal c ↔ sharpConstant ≤ c := by
  constructor
  · exact Global.coefficientLower c
  · intro hc n hn
    obtain ⟨y, hgen, hbound, _⟩ := TailAdapter.globalSharp hf hm hLLS n hn
    refine ⟨y, hgen, hbound.trans ?_⟩
    unfold sharpBound
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Strictness at modulus three is impossible, independently of any upper
bound, finite computation, or analytic hypothesis. -/
theorem noStrictAtThree :
    ¬ ∃ y : ℕ, ¬ generationFails 3 y ∧ (y : ℝ) < sharpBound 3 := by
  rintro ⟨y, hgen, hbound⟩
  rw [sharpAtThree] at hbound
  have hlt : y < 2 := by exact_mod_cast hbound
  exact hgen (Global.belowTwoFails y hlt)

#check sharpWitnessEquality
#print axioms sharpWitnessEquality
#check globalSharpEquality
#print axioms globalSharpEquality
#check globalStrict
#print axioms globalStrict
#check weakUniversalIffCoefficient
#print axioms weakUniversalIffCoefficient
#check noStrictAtThree
#print axioms noStrictAtThree
end FM06.W09.SharpAssembly
