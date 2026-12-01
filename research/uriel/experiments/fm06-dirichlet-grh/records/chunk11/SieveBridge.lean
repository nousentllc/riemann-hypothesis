import BudgetBridge
import WeightData
namespace FM06.C11
open W03Uniform W03Analytic LLS.Check

def selected (q : Nat) (ws : List (Nat × Nat)) := ws.filter (fun pw => q % pw.1 == 0)
def surplus (ws : List (Nat × Nat)) (t : Nat) := (ws.map fun z => z.2-t).sum

theorem selected_count {q : Nat} (d : BD) (hpos : 0<q) (hhi : q < 2^27) :
    (selected q (wList d)).length ≤ 8 := by
  let f := fun (p : Nat) => q % p == 0
  let ps := (primesL.filter (fun p => decide (p ≤ d.x))).filter f
  have nd : ps.Nodup := (primesL_nodup.filter _).filter _
  have sub : ps.toFinset ⊆ q.primeFactors := by
    intro p hp
    simp only [ps,List.mem_toFinset,List.mem_filter,f,beq_iff_eq] at hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesL.mp hp.1.1).2,Nat.dvd_of_mod_eq_zero hp.2,hpos.ne'⟩
  have hc := (Finset.card_le_card sub).trans (at_most_eight hpos hhi)
  rw [List.toFinset_card_of_nodup nd] at hc
  have sizes : (selected q (wList d)).length = ps.length := by
    unfold selected wList ps
    rw [List.filter_map,List.length_map]
    rfl
  rw [sizes]
  exact hc

theorem omit_bound {q p : Nat} (ws : List (Nat × Nat)) (t : Nat)
    (hc : (selected q ws).length ≤ 8) (miss : ¬p ∣ q) :
    sumDiv q ws 0 ≤ 8*t + surplus (ws.filter fun z => z.1 != p) t := by
  let reduced := ws.filter fun z => z.1 != p
  have same : selected q reduced = selected q ws := by
    unfold selected reduced
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    by_cases e : z.1=p
    · simp [e, show q%p ≠ 0 from fun eq => miss (Nat.dvd_of_mod_eq_zero eq)]
    · simp [e]
  have h := capped_filter reduced (fun z => q % z.1 == 0) t
  change ((selected q reduced).map Prod.snd).sum ≤ (selected q reduced).length*t + surplus reduced t at h
  rw [same] at h
  rw [sumDiv_eq,Nat.zero_add]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)

def weightsOf (d : BD) (entries : List PE) : List (Nat × Nat) :=
  entries.map fun e => (e.p, eCost d e)

theorem table (d : BD) (hx : d.x ≤ 700) :
    wList d = weightsOf d (WeightData.entries.filter fun e => decide (e.p ≤ d.x)) := by
  unfold weightsOf
  rw [← WeightData.table_eq,← slice_entries d.x hx,List.map_map]
  rfl

theorem accepted_by {a b budget : Nat} {lo hi : Rat} (d : BD)
    (hd : mkBD 1024 a b = endpoints d lo hi) (hla : 0 ≤ lo) (hx : (d.x : Rat) ≤ 2*lo*lo)
    (h64 : ¬d.x<64) (side : sideOK d=true) (hhi : 0≤hi) (hle : hi≤d.Lb)
    (np : d.x<NP) (weights : wListOK d=true) (hk : 0≤k2 d.x d.s1 d.s2 d.l2)
    (hc : ((budget+1 : Nat) : Rat) ≤ Bq d*(SC : Rat))
    (checks : ∀ q, a≤q → q<b → sumDiv q (wList d) 0 ≤ budget ∨ Ankeny.Checker.checkGen q d.x=true) :
    blockOK 1024 a b=true := by
  let v := endpoints d lo hi
  have hz := hc.trans (mul_le_mul_of_nonneg_right (bq_move d lo hi hk hle) (by positivity))
  obtain ⟨ltbn,floor⟩ := floor_budget hz
  unfold blockOK
  rw [hd]
  have notSmall : ¬(endpoints d lo hi).x<64 := h64
  simp only [notSmall,ite_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨hla,hx⟩,move_side d lo hi side hhi,Or.inr ⟨⟨np,weights⟩,floor,?_⟩⟩
  apply allQ_of_range
  intro q low high
  rcases checks q low (by omega) with h|h
  · have hit : sumDiv q (wList (endpoints d lo hi)) 0 < (Bq (endpoints d lo hi)*(SC:Rat)).floor.toNat := h.trans_lt ltbn
    exact (Bool.or_eq_true_iff).2 (.inl (decide_eq_true hit))
  · change (decide _ || Ankeny.Checker.checkGen q d.x) = true
    exact (Bool.or_eq_true_iff).2 (.inr h)
end FM06.C11
