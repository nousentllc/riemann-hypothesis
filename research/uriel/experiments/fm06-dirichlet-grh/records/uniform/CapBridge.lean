import EightFactors
import FamilyTools
namespace W03Uniform
open LLS.Check

def excess (d : BD) (t : Nat) := ((wList d).map fun z => z.2-t).sum

theorem capped_filter (xs : List (Nat × Nat)) (f : Nat × Nat → Bool) (t : Nat) :
    ((xs.filter f).map Prod.snd).sum ≤ (xs.filter f).length*t + (xs.map fun z => z.2-t).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    by_cases h : f p = true
    · simp [List.filter_cons, h, Nat.succ_mul] at *
      omega
    · simp [List.filter_cons, h] at *
      omega

theorem divisor_bound {q : Nat} (d : BD) (t : Nat) (hpos : 0 < q) (hhi : q < 2^27) :
    sumDiv q (wList d) 0 ≤ 8*t + excess d t := by
  let f := fun (p : Nat) => q % p == 0
  let ps := (primesL.filter (fun p => decide (p ≤ d.x))).filter f
  have nd : ps.Nodup := (primesL_nodup.filter _).filter _
  have sub : ps.toFinset ⊆ q.primeFactors := by
    intro p hp
    simp only [ps, List.mem_toFinset, List.mem_filter, f, beq_iff_eq] at hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesL.mp hp.1.1).2, Nat.dvd_of_mod_eq_zero hp.2, hpos.ne'⟩
  have hcount := (Finset.card_le_card sub).trans (at_most_eight hpos hhi)
  rw [List.toFinset_card_of_nodup nd] at hcount
  have sizes : ((wList d).filter fun pw => q % pw.1 == 0).length = ps.length := by
    unfold wList ps
    rw [List.filter_map, List.length_map]
    rfl
  rw [sumDiv_eq, Nat.zero_add]
  refine (capped_filter _ _ t).trans ?_
  rw [sizes]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) _

theorem allQ_of_range (f : Nat → Bool) (n a : Nat)
    (h : ∀ q, a ≤ q → q < a+n → f q = true) : allQ f a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [allQ, Bool.and_eq_true]
    exact ⟨h a (by omega) (by omega), ih _ (fun q lo hi => h q (by omega) (by omega))⟩

end W03Uniform
