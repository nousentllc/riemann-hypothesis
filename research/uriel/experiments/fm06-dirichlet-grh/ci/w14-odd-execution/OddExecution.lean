import FastRouting
import OddBudget

namespace FM06.OddExecution
open FM06.Obstruction FM06.Conductor FM06.Certificate FM06.Coordinates
  FM06.Interpretation FM06.Raw FM06.Fast FM06.OddBudget

structure BudgetBlock where
  low : ℕ
  rank : RankData

def labels (f : Factors) (l : ℕ) (c : RankData) : List ℕ :=
  (rawActive f l).map c.label

theorem labelsSpec {n l : ℕ} {f : Factors} (hf : rawFactorCheck n f=true)
    (c : RankData) :
    (labels f l c).toFinset = selectedLabels (interpretFactors f) l (interpretRank c) := by
  ext p
  simp only [labels,List.mem_toFinset,List.mem_map,selectedLabels,Finset.mem_image]
  rw [← rawActiveSet (l:=l) hf]
  simp [interpretRank]

def blocksDisjoint (f : Factors) (l : ℕ) : List BudgetBlock → Bool
  | [] => true
  | c::cs =>
    (cs.all (fun d => (labels f l c.rank).all
      (fun q => !(labels f l d.rank).contains q))) && blocksDisjoint f l cs

noncomputable def asBudget (f : Factors) (l : ℕ) (b : BudgetBlock) : ℕ × Finset ℕ :=
  (b.low,selectedLabels (interpretFactors f) l (interpretRank b.rank))

theorem blocksDisjointSpec {n l : ℕ} {f : Factors} (hf : rawFactorCheck n f=true)
    (bs : List BudgetBlock) (h : blocksDisjoint f l bs=true) :
    (bs.map (asBudget f l)).Pairwise (fun a b => Disjoint a.2 b.2) := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    simp only [blocksDisjoint,Bool.and_eq_true] at h
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih h.2⟩
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    apply Finset.disjoint_left.mpr
    intro q hq hr
    change q ∈ selectedLabels (interpretFactors f) l (interpretRank c.rank) at hq
    change q ∈ selectedLabels (interpretFactors f) l (interpretRank e.rank) at hr
    rw [← labelsSpec hf, List.mem_toFinset] at hq hr
    have hv := List.all_eq_true.mp (List.all_eq_true.mp h.1 e he) q hq
    simp [hr] at hv

def budgetCheck (n l y B : ℕ) (f : Factors) (bs : List BudgetBlock) : Bool :=
  factorFast n f &&
  (bs.all (fun b => fullFast n l y f b.rank &&
      (labels f l b.rank).all (fun q => decide (b.low≤q))) &&
   (blocksDisjoint f l bs && decide (B<n*(bs.map BudgetBlock.low).prod)))

theorem budgetCheckSound {n l y B : ℕ} {f : Factors} {bs : List BudgetBlock}
    (h : budgetCheck n l y B f bs=true) (χ : DirichletCharacter ℂ n)
    (ho : orderOf χ=l) : B<obstructionCost n y χ := by
  simp only [budgetCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hbs,hd,hB⟩ := h
  have hraw : rawFactorCheck n f=true := (factorFastEq n f) ▸ hf
  apply conductorBudgetExcluded (interpretFactors f) χ ho (bs.map (asBudget f l))
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have hh := (List.all_eq_true.mp hbs c hc)
    simp only [Bool.and_eq_true] at hh
    refine ⟨interpretRank c.rank,?_,rfl⟩
    exact decide_eq_true ((rawFullEquiv f c.rank hraw).mp ((fullFastEq n l y f c.rank) ▸ hh.1))
  · intro b hb q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    change q ∈ selectedLabels (interpretFactors f) l (interpretRank c.rank) at hq
    rw [← labelsSpec hraw,List.mem_toFinset] at hq
    have hh := List.all_eq_true.mp hbs c hc
    simp only [Bool.and_eq_true] at hh
    exact of_decide_eq_true (List.all_eq_true.mp hh.2 q hq)
  · exact blocksDisjointSpec hraw bs hd
  · simpa [List.map_map,Function.comp_def,asBudget] using hB

/-- Zero cutoff identifies the primitive conductor as its own minimal cost.
This permits reuse of the verified orderKeys route with no new classifier. -/
theorem zeroCost {f : ℕ} (χ : DirichletCharacter ℂ f) :
    obstructionCost f 0 χ=f := by
  have hs : suppressed f 0 χ=∅ := by
    ext q
    constructor
    · intro hq
      have hp := mem_suppressed_iff.mp hq
      have h2 := hp.1.two_le
      omega
    · intro hq
      simp at hq
  simp [obstructionCost,hs]

theorem conductorCandidate {f l : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l)
    (ho : orderOf χ=l) (hp : χ.IsPrimitive) :
    3≤f ∧ OddMinimalCandidate f 0 l := by
  constructor
  · simpa only [zeroCost] using (oddPrimitiveCostGeThree (y:=0) χ hl hl3 ho hp)
  · simpa only [zeroCost] using (oddPrimitiveCostCandidate (y:=0) χ hl hl3 ho hp)

def blockBudget (lo hi B y : ℕ) (fs table : ℕ → Factors)
    (supply : ℕ → ℕ → List BudgetBlock) : Bool :=
  (List.range (hi+1-lo)).all (fun j =>
    let f := lo+j
    if f<3 then true else
      factorFast f (fs f) &&
      (if shapeFast f (fs f) then
        tableCheck f 0 (fs f) table &&
        (orderKeys f 0 (fs f) table).all
          (fun l => budgetCheck f l y B (fs f) (supply f l))
      else true))

theorem blockBudgetSound {lo hi B y f l : ℕ} [NeZero f]
    {fs table : ℕ → Factors} {supply : ℕ → ℕ → List BudgetBlock}
    (h : blockBudget lo hi B y fs table supply=true) (hlo : lo≤f) (hhi : f≤hi)
    (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l)
    (ho : orderOf χ=l) (hp : χ.IsPrimitive) :
    B<obstructionCost f y χ := by
  obtain ⟨hf3,hc⟩ := conductorCandidate χ hl hl3 ho hp
  unfold blockBudget at h
  have hj : f-lo ∈ List.range (hi+1-lo) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (f-lo) hj
  have he : lo+(f-lo)=f := by omega
  simp only [he,if_neg (not_lt.mpr hf3),Bool.and_eq_true] at hh
  have hf := hh.1
  have hs := (shapeFastSpec hf).mpr (oddCandidatePassesShape hc)
  have ht : tableCheck f 0 (fs f) table=true ∧
      (orderKeys f 0 (fs f) table).all (fun l => budgetCheck f l y B (fs f) (supply f l))=true := by
    simpa only [hs,if_true,Bool.and_eq_true] using hh.2
  have hm : l∈orderKeys f 0 (fs f) table := by
    apply List.mem_toFinset.mp
    rw [orderKeysCorrect hf ht.1]
    exact oddCandidateOrderListed (NeZero.ne f) hc
  exact budgetCheckSound (List.all_eq_true.mp ht.2 l hm) χ ho

/-- No odd conductor/order pair can be skipped by the data producer. -/
theorem coveredOddBudgets {B y f l : ℕ} [NeZero f]
    (fs table : ℕ → Factors) (supply : ℕ → ℕ → List BudgetBlock)
    (hcover : ∀ (m : ℕ), 3 ≤ m → m ≤ B → ∃ (lo hi : ℕ), lo ≤ m ∧ m ≤ hi ∧
      blockBudget lo hi B y fs table supply=true)
    (hf : f≤B) (χ : DirichletCharacter ℂ f) (hl : l.Prime) (hl3 : 3≤l)
    (ho : orderOf χ=l) (hp : χ.IsPrimitive) : B<obstructionCost f y χ := by
  obtain ⟨lo,hi,hlo,hhi,h⟩ := hcover f (conductorCandidate χ hl hl3 ho hp).1 hf
  exact blockBudgetSound h hlo hhi χ hl hl3 ho hp

#print axioms BudgetBlock
#print axioms labels
#print axioms labelsSpec
#print axioms blocksDisjoint
#print axioms asBudget
#print axioms blocksDisjointSpec
#print axioms budgetCheck
#print axioms budgetCheckSound
#print axioms zeroCost
#print axioms conductorCandidate
#print axioms blockBudget
#print axioms blockBudgetSound
#print axioms coveredOddBudgets
end FM06.OddExecution
