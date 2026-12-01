import Miller.Test

namespace FM06

def millerWithCutoff (n B : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else (List.range' 1 (min (n - 1) B)).all (Miller.sppBool n)

theorem millerWithCutoff_iff_prime
    (h : Miller.BachSubgroupBound 2) (n B : ℕ)
    (hB : Nat.floor (2 * Real.log n ^ 2) ≤ B) :
    millerWithCutoff n B = true ↔ n.Prime := by
  unfold millerWithCutoff
  split_ifs with hsmall htwo heven
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst n
    norm_num
  · simp only [false_iff]
    intro hp
    rcases hp.eq_two_or_odd' with h2 | ho
    · exact htwo h2
    · rw [Nat.odd_iff] at ho
      omega
  · have hn : Odd n := Nat.odd_iff.mpr (by omega)
    have h1 : 1 < n := by omega
    have hall : (List.range' 1 (min (n - 1) B)).all (Miller.sppBool n) = true ↔
        ∀ a, 1 ≤ a → a ≤ min (n - 1) B → Miller.IsStrongProbablePrime n a := by
      rw [List.all_eq_true]
      simp only [List.mem_range'_1, Miller.sppBool_iff (by omega : 0 < n)]
      exact ⟨fun H a ha1 ha2 => H a ⟨ha1, by omega⟩,
        fun H a ha => H a ha.1 (by omega)⟩
    rw [hall]
    constructor
    · intro H
      refine (Miller.prime_iff_of_bach h n hn h1).mpr fun a ha0 han hac => H a ha0 ?_
      exact le_min (by omega) ((Nat.le_floor hac).trans hB)
    · intro hp a ha1 ha2
      exact Miller.isStrongProbablePrime_of_prime hp ha1 (by omega)

/-- The real floor is a specification; the executable function receives a natural cutoff. -/
theorem exactCutoff_iff_prime (h : Miller.BachSubgroupBound 2) (n : ℕ) :
    millerWithCutoff n (Nat.floor (2 * Real.log n ^ 2)) = true ↔ n.Prime :=
  millerWithCutoff_iff_prime h n _ le_rfl

#print axioms millerWithCutoff_iff_prime
#print axioms exactCutoff_iff_prime
#check exactCutoff_iff_prime
#guard millerWithCutoff 0 0 = false
#guard millerWithCutoff 2 0 = true
#guard millerWithCutoff 2047 116 = false

end FM06
