import BudgetBridge
import WeightData
import AllFamilies
namespace FM06.C13
open W03Uniform W03Analytic LLS.Check
theorem eight {q : Nat} (hq : 0 < q) (hmax : q < 223092870) : q.primeFactors.card ≤ 8 := by
  by_contra! hc
  have hk : 9 ≤ q.primeFactors.card := hc
  let f := q.primeFactors.orderEmbOfCardLe hk
  have mem (i : Fin 9) : f i ∈ q.primeFactors := q.primeFactors.orderEmbOfCardLe_mem hk i
  have prime (i : Fin 9) := Nat.prime_of_mem_primeFactors (mem i)
  have h0 : 2 ≤ f 0 := (prime 0).two_le
  have h1 : 3 ≤ f 1 := by
    have grow : f 0 < f 1 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 3, 2 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 1, bad⟩ (by change 2 < f 1; omega) (prime _)
  have h2 : 5 ≤ f 2 := by
    have grow : f 1 < f 2 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 5, 3 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 2, bad⟩ (by change 3 < f 2; omega) (prime _)
  have h3 : 7 ≤ f 3 := by
    have grow : f 2 < f 3 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 7, 5 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 3, bad⟩ (by change 5 < f 3; omega) (prime _)
  have h4 : 11 ≤ f 4 := by
    have grow : f 3 < f 4 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 11, 7 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 4, bad⟩ (by change 7 < f 4; omega) (prime _)
  have h5 : 13 ≤ f 5 := by
    have grow : f 4 < f 5 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 13, 11 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 5, bad⟩ (by change 11 < f 5; omega) (prime _)
  have h6 : 17 ≤ f 6 := by
    have grow : f 5 < f 6 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 17, 13 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 6, bad⟩ (by change 13 < f 6; omega) (prime _)
  have h7 : 19 ≤ f 7 := by
    have grow : f 6 < f 7 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 19, 17 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 7, bad⟩ (by change 17 < f 7; omega) (prime _)
  have h8 : 23 ≤ f 8 := by
    have grow : f 7 < f 8 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 23, 19 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 8, bad⟩ (by change 19 < f 8; omega) (prime _)
  have each (j : Fin 9) : firstNine j ≤ f j := by
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
  have lower := Finset.prod_le_prod (s := Finset.univ) (fun i _ => each i)
  have product : (∏ i : Fin 9, firstNine i) = 223092870 := by decide +kernel
  rw [product] at lower
  have inc : Finset.univ.map f.toEmbedding ⊆ q.primeFactors := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact mem i
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun n : Nat => n) inc
  rw [Finset.prod_map] at dv
  have bound : (∏ i : Fin 9, f i) ≤ q := Nat.le_of_dvd hq (dvd_trans dv q.prod_primeFactors_dvd)
  omega
theorem capBound {q : Nat} (d : BD) (t : Nat) (hpos : 0 < q) (hhi : q < 223092870) :
    sumDiv q (wList d) 0 ≤ 8*t + excess d t := by
  let f := fun (p : Nat) => q % p == 0
  let ps := (primesL.filter (fun p => decide (p ≤ d.x))).filter f
  have nd : ps.Nodup := (primesL_nodup.filter _).filter _
  have sub : ps.toFinset ⊆ q.primeFactors := by
    intro p hp
    simp only [ps, List.mem_toFinset, List.mem_filter, f, beq_iff_eq] at hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesL.mp hp.1.1).2, Nat.dvd_of_mod_eq_zero hp.2, hpos.ne'⟩
  have hcount := (Finset.card_le_card sub).trans (eight hpos hhi)
  rw [List.toFinset_card_of_nodup nd] at hcount
  have sizes : ((wList d).filter fun pw => q % pw.1 == 0).length = ps.length := by
    unfold wList ps
    rw [List.filter_map, List.length_map]
    rfl
  rw [sumDiv_eq, Nat.zero_add]
  refine (capped_filter _ _ t).trans ?_
  rw [sizes]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) _

set_option maxRecDepth 80000
set_option maxHeartbeats 10000000
def originalData := endpoints Families.N700.base (187149738681/10000000000 : Rat) (1502071601643/80000000000 : Rat)
theorem original_first : blockOK 1024 134217728 142606336 = true := by
  let d := originalData
  have ha : logLo 134217728 1024 = (187149738681/10000000000 : Rat) :=
    lo_bits (certified_bits 134217728 1024 27648 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 142606336 1024 = (1502071601643/80000000000 : Rat) :=
    hi_bits (certified_bits 142606336 1024 27737 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [Families.N700.core_eq] at hd
  have cost : 8*102059991620 + excess d 102059991620 ≤ 1553665443957 := by
    rw [excess_entries, slice_entries d.x (by decide), WeightData.table_eq]
    decide +kernel
  have weights : wListOK d = true := by
    rw [ok_entries, slice_entries d.x (by decide), WeightData.table_eq]
    decide +kernel
  apply via_divisors 134217728 142606336 d 1631281136341 (wList d) hd (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide) weights (by decide +kernel) (by decide +kernel) rfl
  apply allQ_of_range
  intro q lo up
  apply decide_eq_true
  exact ((capBound d 102059991620 (by omega) (by omega)).trans cost).trans_lt (by decide)
#print axioms original_first
end FM06.C13
