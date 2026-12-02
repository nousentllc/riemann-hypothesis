import LowerUnified
import NumericFamily1_12
import RemainingLift1_12
namespace FM06.LowerSum1_301
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 301 = (926436121341123365376275874686424739614408176944766951053237528302702120070730238111073493892897434206772825681223844785934336945521449/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 301 700 (by decide), primes_eq, entries_eq]
  exact s_0_302
end FM06.LowerSum1_301
namespace FM06.Lower.C1.N301
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 301 = base := by
  unfold coreData; simp only [show 301<NP by decide,ite_true,FM06.LowerSum1_301.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 213006≤q) (hi : q<217196) :
    sumDiv q (wList anchor) 0 ≤ 820625426860 ∨ Ankeny.Checker.checkGen q 301=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=820625426860) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q214830.fallback
    · exact Q217140.fallback
    · exact Q214830.fallback
    · exact Q217140.fallback
    · exact Q215670.fallback
    · exact Q214200.fallback
    · exact Q215460.fallback
    · exact Q213150.fallback
    · exact Q214830.fallback
    · exact Q215250.fallback
    · exact Q216720.fallback
    · exact Q217140.fallback
    · exact Q214620.fallback
    · exact Q215670.fallback
    · exact Q216300.fallback
    · exact Q213570.fallback
    · exact Q213360.fallback
    · exact Q214500.fallback
    · exact Q213180.fallback
    · exact Q213180.fallback
    · exact Q214830.fallback
    · exact Q217140.fallback
    · exact Q214890.fallback
    · exact Q215280.fallback
    · exact Q214890.fallback
    · exact Q215670.fallback
    · exact Q213180.fallback
    · exact Q214890.fallback
    · exact Q216216.fallback
    · exact Q214830.fallback
    · exact Q217140.fallback
    · exact Q213486.fallback
    · exact Q213486.fallback
    · exact Q215670.fallback
    · exact Q213486.fallback
    · exact Q214620.fallback
    · exact Q215670.fallback
    · exact Q216300.fallback
    · exact Q213180.fallback
    · exact Q213486.fallback
    · exact Q214890.fallback
    · exact Q214890.fallback
    · exact Q214830.fallback
    · exact Q217140.fallback
    · exact Q213180.fallback
    · exact Q214890.fallback
    · exact Q215280.fallback
    · exact Q213486.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N301
namespace FM06.LowerSum1_302
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 302 = (1854346715383277543706574314988334705686617960226764222549969788064767510695810140577566979518427305261280594679069901245917603553159773/447953490720740134009114565850132258268779536999835041556498232989609967569614459164184141359412081984310239942712626423040000000000000 : Rat) := by
  rw [ces_terms_cap 302 700 (by decide), primes_eq, entries_eq]
  exact s_0_303
end FM06.LowerSum1_302
namespace FM06.Lower.C1.N302
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 302 = base := by
  unfold coreData; simp only [show 302<NP by decide,ite_true,FM06.LowerSum1_302.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 217196≤q) (hi : q<221684) :
    sumDiv q (wList anchor) 0 ≤ 822839557689 ∨ Ankeny.Checker.checkGen q 302=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=822839557689) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q219450.fallback
    · exact Q218400.fallback
    · exact Q221130.fallback
    · exact Q221340.fallback
    · exact Q217770.fallback
    · exact Q217770.fallback
    · exact Q221340.fallback
    · exact Q219450.fallback
    · exact Q217350.fallback
    · exact Q219240.fallback
    · exact Q221340.fallback
    · exact Q217560.fallback
    · exact Q217770.fallback
    · exact Q220080.fallback
    · exact Q218790.fallback
    · exact Q218790.fallback
    · exact Q219450.fallback
    · exact Q220110.fallback
    · exact Q220110.fallback
    · exact Q219780.fallback
    · exact Q218790.fallback
    · exact Q221340.fallback
    · exact Q217770.fallback
    · exact Q220110.fallback
    · exact Q220080.fallback
    · exact Q219912.fallback
    · exact Q219450.fallback
    · exact Q221340.fallback
    · exact Q217770.fallback
    · exact Q218790.fallback
    · exact Q220110.fallback
    · exact Q220110.fallback
    · exact Q219450.fallback
    · exact Q221340.fallback
    · exact Q218790.fallback
    · exact Q220110.fallback
    · exact Q220110.fallback
    · exact Q219450.fallback
    · exact Q218790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N302
