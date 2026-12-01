import Miller.Test

namespace FM06

/-- Total wrapper for the existing pinned Miller test. -/
def deterministicMiller (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else Miller.millerTest n

theorem deterministicMiller_iff_prime (h : Miller.BachSubgroupBound 2) (n : ℕ) :
    deterministicMiller n = true ↔ n.Prime := by
  unfold deterministicMiller
  split_ifs with hsmall htwo heven
  · simp only [Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · subst n
    norm_num
  · simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases hp.eq_two_or_odd' with h2 | ho
    · exact htwo h2
    · rw [Nat.odd_iff] at ho
      omega
  · exact Miller.millerTest_iff_prime h (Nat.odd_iff.mpr (by omega)) (by omega)

#print axioms deterministicMiller_iff_prime
#check deterministicMiller_iff_prime
#guard deterministicMiller 0 = false
#guard deterministicMiller 1 = false
#guard deterministicMiller 2 = true
#guard deterministicMiller 4 = false
#guard deterministicMiller 2047 = false

end FM06
