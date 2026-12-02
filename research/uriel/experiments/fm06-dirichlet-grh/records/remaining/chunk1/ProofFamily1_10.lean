import LowerUnified
import NumericFamily1_10
import RemainingLift1_10
namespace FM06.LowerSum1_297
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 297 = (923437530393572486506815842256279699949384034764002258972864404392077825744712738883216002288486687216766408969978673570023382346468949/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 297 700 (by decide), primes_eq, entries_eq]
  exact s_0_298
end FM06.LowerSum1_297
namespace FM06.Lower.C1.N297
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 297 = base := by
  unfold coreData; simp only [show 297<NP by decide,ite_true,FM06.LowerSum1_297.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 196087≤q) (hi : q<200137) :
    sumDiv q (wList anchor) 0 ≤ 811767057811 ∨ Ankeny.Checker.checkGen q 297=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=811767057811) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q196350.fallback
    · exact Q198660.fallback
    · exact Q196350.fallback
    · exact Q198660.fallback
    · exact Q199290.fallback
    · exact Q196560.fallback
    · exact Q199290.fallback
    · exact Q196350.fallback
    · exact Q199920.fallback
    · exact Q199500.fallback
    · exact Q198030.fallback
    · exact Q198030.fallback
    · exact Q198660.fallback
    · exact Q197400.fallback
    · exact Q198240.fallback
    · exact Q196980.fallback
    · exact Q199290.fallback
    · exact Q199080.fallback
    · exact Q197820.fallback
    · exact Q197340.fallback
    · exact Q196350.fallback
    · exact Q197340.fallback
    · exact Q198660.fallback
    · exact Q198900.fallback
    · exact Q200070.fallback
    · exact Q197340.fallback
    · exact Q199290.fallback
    · exact Q199410.fallback
    · exact Q198030.fallback
    · exact Q198198.fallback
    · exact Q196350.fallback
    · exact Q198660.fallback
    · exact Q199290.fallback
    · exact Q198030.fallback
    · exact Q198240.fallback
    · exact Q199080.fallback
    · exact Q197340.fallback
    · exact Q198660.fallback
    · exact Q198030.fallback
    · exact Q196350.fallback
    · exact Q198660.fallback
    · exact Q198030.fallback
    · exact Q197340.fallback
    · exact Q197340.fallback
    · exact Q199410.fallback
    · exact Q196350.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N297
namespace FM06.LowerSum1_298
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 298 = (1848389449839515467207771734447917884696036973548826954717863557604789733019847067141574798155711016789223978057549287636672934716956023/447953490720740134009114565850132258268779536999835041556498232989609967569614459164184141359412081984310239942712626423040000000000000 : Rat) := by
  rw [ces_terms_cap 298 700 (by decide), primes_eq, entries_eq]
  exact s_0_299
end FM06.LowerSum1_298
namespace FM06.Lower.C1.N298
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 298 = base := by
  unfold coreData; simp only [show 298<NP by decide,ite_true,FM06.LowerSum1_298.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 200137≤q) (hi : q<204470) :
    sumDiv q (wList anchor) 0 ≤ 813935720203 ∨ Ankeny.Checker.checkGen q 298=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=813935720203) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q200970.fallback
    · exact Q200970.fallback
    · exact Q203280.fallback
    · exact Q202020.fallback
    · exact Q203490.fallback
    · exact Q203490.fallback
    · exact Q202860.fallback
    · exact Q200970.fallback
    · exact Q201810.fallback
    · exact Q202020.fallback
    · exact Q200340.fallback
    · exact Q203700.fallback
    · exact Q202230.fallback
    · exact Q201390.fallback
    · exact Q204330.fallback
    · exact Q200550.fallback
    · exact Q202650.fallback
    · exact Q201630.fallback
    · exact Q201960.fallback
    · exact Q200640.fallback
    · exact Q200970.fallback
    · exact Q202950.fallback
    · exact Q201630.fallback
    · exact Q203580.fallback
    · exact Q202020.fallback
    · exact Q201630.fallback
    · exact Q203490.fallback
    · exact Q202230.fallback
    · exact Q201390.fallback
    · exact Q204204.fallback
    · exact Q204204.fallback
    · exact Q201894.fallback
    · exact Q201894.fallback
    · exact Q200970.fallback
    · exact Q204204.fallback
    · exact Q202020.fallback
    · exact Q203490.fallback
    · exact Q201894.fallback
    · exact Q203700.fallback
    · exact Q202230.fallback
    · exact Q204204.fallback
    · exact Q201630.fallback
    · exact Q201894.fallback
    · exact Q201630.fallback
    · exact Q202020.fallback
    · exact Q201630.fallback
    · exact Q201894.fallback
    · exact Q200970.fallback
    · exact Q202020.fallback
    · exact Q203490.fallback
    · exact Q202020.fallback
    · exact Q201630.fallback
    · exact Q203580.fallback
    · exact Q204204.fallback
    · exact Q201894.fallback
    · exact Q201894.fallback
    · exact Q203490.fallback
    · exact Q204204.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N298
