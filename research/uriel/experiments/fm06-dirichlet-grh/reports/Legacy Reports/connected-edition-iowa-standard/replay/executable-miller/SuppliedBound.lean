import PythonBase
import CertifiedCutoff

namespace FM06.SquareLoop

/-- Decision bit of the adapter once its integer bound B is supplied. The Python loop
    starts at base 2 and includes its upper endpoint. -/
def withBound (n B : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else (List.range' 2 (min (n - 1) B - 1)).all (guardedBase n)

theorem withBound_eq {n B : ℕ} : withBound n B = FM06.millerWithCutoff n B := by
  unfold withBound FM06.millerWithCutoff
  split_ifs with hsmall htwo heven
  · rfl
  · rfl
  · rfl
  · have h1 : 1 < n := by omega
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have hbase : Miller.sppBool n 1 = true := by
      apply (Miller.sppBool_iff (by omega) 1).mpr
      exact (Miller.isStrongProbablePrime_iff n 1).mpr (Or.inl (by simp))
    have htest : guardedBase n = Miller.sppBool n := funext (guardedBase_eq_pinned hodd h1)
    rw [htest]
    cases min (n - 1) B with
    | zero => rfl
    | succ k => simp [List.range'_succ, hbase]

theorem withBound_iff_prime (h : Miller.BachSubgroupBound 2) (n B : ℕ)
    (hB : Nat.floor (2 * Real.log n ^ 2) ≤ B) :
    withBound n B = true ↔ n.Prime := by
  rw [withBound_eq]
  exact FM06.millerWithCutoff_iff_prime h n B hB

#print axioms withBound_eq
#print axioms withBound_iff_prime

end FM06.SquareLoop
