import LowerUnified
import NumericFamily1_16
import RemainingLift1_16
namespace FM06.LowerSum1_309
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 309 = (286193825473974491133984862470216164837043709297922702689155232472291698490257347937117338622757449576348507395589517268638733477506122343/68760860825633610570399085857995301644257658929474678878922478763905130021935819481702265698669754584591621831206388155936640000000000000 : Rat) := by
  rw [ces_terms_cap 309 700 (by decide), primes_eq, entries_eq]
  exact s_0_310
end FM06.LowerSum1_309
namespace FM06.Lower.C1.N309
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 309 = base := by
  unfold coreData; simp only [show 309<NP by decide,ite_true,FM06.LowerSum1_309.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 250384≤q) (hi : q<255558) :
    sumDiv q (wList anchor) 0 ≤ 838203769920 ∨ Ankeny.Checker.checkGen q 309=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=838203769920) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q251790.fallback
    · exact Q251790.fallback
    · exact Q254100.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q253470.fallback
    · exact Q251370.fallback
    · exact Q255360.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q252840.fallback
    · exact Q253260.fallback
    · exact Q253470.fallback
    · exact Q251790.fallback
    · exact Q253110.fallback
    · exact Q252450.fallback
    · exact Q250800.fallback
    · exact Q250470.fallback
    · exact Q253110.fallback
    · exact Q251790.fallback
    · exact Q251940.fallback
    · exact Q251940.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q253110.fallback
    · exact Q251940.fallback
    · exact Q253470.fallback
    · exact Q252252.fallback
    · exact Q254562.fallback
    · exact Q254562.fallback
    · exact Q251790.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q253470.fallback
    · exact Q254562.fallback
    · exact Q253110.fallback
    · exact Q254562.fallback
    · exact Q253110.fallback
    · exact Q251940.fallback
    · exact Q253110.fallback
    · exact Q251160.fallback
    · exact Q253890.fallback
    · exact Q251940.fallback
    · exact Q254562.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N309
namespace FM06.LowerSum1_310
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 310 = (572825436864789370455476123068216927943855831807926094303986468062073592217401235428490257538343916874252392593902842455984720054158750061/137521721651267221140798171715990603288515317858949357757844957527810260043871638963404531397339509169183243662412776311873280000000000000 : Rat) := by
  rw [ces_terms_cap 310 700 (by decide), primes_eq, entries_eq]
  exact s_0_311
end FM06.LowerSum1_310
namespace FM06.Lower.C1.N310
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 310 = base := by
  unfold coreData; simp only [show 310<NP by decide,ite_true,FM06.LowerSum1_310.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 255558≤q) (hi : q<260586) :
    sumDiv q (wList anchor) 0 ≤ 840447034601 ∨ Ankeny.Checker.checkGen q 310=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=840447034601) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q256410.fallback
    · exact Q256410.fallback
    · exact Q258720.fallback
    · exact Q259350.fallback
    · exact Q256620.fallback
    · exact Q256620.fallback
    · exact Q259350.fallback
    · exact Q257040.fallback
    · exact Q259350.fallback
    · exact Q255990.fallback
    · exact Q255780.fallback
    · exact Q260400.fallback
    · exact Q256410.fallback
    · exact Q258300.fallback
    · exact Q256620.fallback
    · exact Q255990.fallback
    · exact Q260190.fallback
    · exact Q256200.fallback
    · exact Q257400.fallback
    · exact Q258060.fallback
    · exact Q257070.fallback
    · exact Q258060.fallback
    · exact Q256410.fallback
    · exact Q257070.fallback
    · exact Q258570.fallback
    · exact Q259350.fallback
    · exact Q260130.fallback
    · exact Q260130.fallback
    · exact Q256620.fallback
    · exact Q258060.fallback
    · exact Q257070.fallback
    · exact Q260130.fallback
    · exact Q255990.fallback
    · exact Q258258.fallback
    · exact Q256410.fallback
    · exact Q258258.fallback
    · exact Q259350.fallback
    · exact Q258258.fallback
    · exact Q256620.fallback
    · exact Q255990.fallback
    · exact Q258258.fallback
    · exact Q258060.fallback
    · exact Q257070.fallback
    · exact Q258258.fallback
    · exact Q260130.fallback
    · exact Q258258.fallback
    · exact Q257070.fallback
    · exact Q256410.fallback
    · exact Q259350.fallback
    · exact Q256620.fallback
    · exact Q258060.fallback
    · exact Q258060.fallback
    · exact Q260130.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N310
