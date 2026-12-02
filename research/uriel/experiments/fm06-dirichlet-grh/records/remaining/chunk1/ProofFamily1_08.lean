import LowerUnified
import NumericFamily1_08
import RemainingLift1_08
namespace FM06.LowerSum1_293
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 293 = (920357066655644791832046320886062440771321690748950476323743891432699284474640154352208818080542540991537974055013497679275268577476449/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 293 700 (by decide), primes_eq, entries_eq]
  exact s_0_294
end FM06.LowerSum1_293
namespace FM06.Lower.C1.N293
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 293 = base := by
  unfold coreData; simp only [show 293<NP by decide,ite_true,FM06.LowerSum1_293.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 180692≤q) (hi : q<184423) :
    sumDiv q (wList anchor) 0 ≤ 802779980329 ∨ Ankeny.Checker.checkGen q 293=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=802779980329) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q182490.fallback
    · exact Q182910.fallback
    · exact Q182070.fallback
    · exact Q183540.fallback
    · exact Q183540.fallback
    · exact Q182700.fallback
    · exact Q182280.fallback
    · exact Q180810.fallback
    · exact Q182910.fallback
    · exact Q183960.fallback
    · exact Q182490.fallback
    · exact Q183330.fallback
    · exact Q183120.fallback
    · exact Q181650.fallback
    · exact Q181830.fallback
    · exact Q182160.fallback
    · exact Q181830.fallback
    · exact Q184140.fallback
    · exact Q183150.fallback
    · exact Q181170.fallback
    · exact Q182490.fallback
    · exact Q180960.fallback
    · exact Q181350.fallback
    · exact Q182910.fallback
    · exact Q184110.fallback
    · exact Q183540.fallback
    · exact Q181830.fallback
    · exact Q182490.fallback
    · exact Q183330.fallback
    · exact Q183120.fallback
    · exact Q184338.fallback
    · exact Q182490.fallback
    · exact Q182910.fallback
    · exact Q183540.fallback
    · exact Q182910.fallback
    · exact Q182490.fallback
    · exact Q183330.fallback
    · exact Q183120.fallback
    · exact Q181830.fallback
    · exact Q181170.fallback
    · exact Q182490.fallback
    · exact Q182910.fallback
    · exact Q181830.fallback
    · exact Q182490.fallback
    · exact Q182910.fallback
    · exact Q183540.fallback
    · exact Q182700.fallback
    · exact Q182280.fallback
    · exact Q181830.fallback
    · exact Q182160.fallback
    · exact Q181830.fallback
    · exact Q180960.fallback
    · exact Q183540.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N293
namespace FM06.LowerSum1_294
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 294 = (1842270081831977551892675206137693803270338136893258740822298654207125485203041461095079428184485441556022963704830834201326370130107273/447953490720740134009114565850132258268779536999835041556498232989609967569614459164184141359412081984310239942712626423040000000000000 : Rat) := by
  rw [ces_terms_cap 294 700 (by decide), primes_eq, entries_eq]
  exact s_0_295
end FM06.LowerSum1_294
namespace FM06.Lower.C1.N294
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 294 = base := by
  unfold coreData; simp only [show 294<NP by decide,ite_true,FM06.LowerSum1_294.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 184423≤q) (hi : q<188232) :
    sumDiv q (wList anchor) 0 ≤ 805058144838 ∨ Ankeny.Checker.checkGen q 294=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=805058144838) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q184800.fallback
    · exact Q187110.fallback
    · exact Q185640.fallback
    · exact Q185640.fallback
    · exact Q187530.fallback
    · exact Q186480.fallback
    · exact Q187530.fallback
    · exact Q185850.fallback
    · exact Q186900.fallback
    · exact Q186690.fallback
    · exact Q187740.fallback
    · exact Q187950.fallback
    · exact Q187320.fallback
    · exact Q184590.fallback
    · exact Q184470.fallback
    · exact Q185130.fallback
    · exact Q188100.fallback
    · exact Q184470.fallback
    · exact Q186120.fallback
    · exact Q185640.fallback
    · exact Q185250.fallback
    · exact Q187590.fallback
    · exact Q184470.fallback
    · exact Q187680.fallback
    · exact Q187530.fallback
    · exact Q186900.fallback
    · exact Q186690.fallback
    · exact Q187740.fallback
    · exact Q186186.fallback
    · exact Q186186.fallback
    · exact Q185640.fallback
    · exact Q186732.fallback
    · exact Q186186.fallback
    · exact Q187530.fallback
    · exact Q185850.fallback
    · exact Q186900.fallback
    · exact Q186186.fallback
    · exact Q184470.fallback
    · exact Q186186.fallback
    · exact Q186120.fallback
    · exact Q186186.fallback
    · exact Q187530.fallback
    · exact Q185640.fallback
    · exact Q187530.fallback
    · exact Q186480.fallback
    · exact Q184470.fallback
    · exact Q187680.fallback
    · exact Q186186.fallback
    · exact Q185640.fallback
    · exact Q186732.fallback
    · exact Q185640.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N294
