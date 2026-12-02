import LowerUnified
import NumericFamily2_11
import RemainingLift2_11
namespace FM06.LowerSum2_333
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 333 = (2975427138863361624340284478646808919725760509391728148169794253974545530585280420274411540532100463126515060261877809016827458729402853311544674123/702317172553012993507783544391186584960181336732643089624023739870982810884920393171037147153645932131231198747282157426365512644231040000000000000 : Rat) := by
  rw [ces_terms_cap 333 700 (by decide), primes_eq, entries_eq]
  exact s_0_334
end FM06.LowerSum2_333
namespace FM06.Lower.C2.N333
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 333 = base := by
  unfold coreData; simp only [show 333<NP by decide,ite_true,FM06.LowerSum2_333.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 402110≤q) (hi : q<410027) :
    sumDiv q (wList anchor) 0 ≤ 890860270036 ∨ Ankeny.Checker.checkGen q 333=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=890860270036) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q408870.fallback
    · exact Q404250.fallback
    · exact Q406560.fallback
    · exact Q408870.fallback
    · exact Q404040.fallback
    · exact Q406770.fallback
    · exact Q404040.fallback
    · exact Q406770.fallback
    · exact Q409500.fallback
    · exact Q406980.fallback
    · exact Q403410.fallback
    · exact Q403410.fallback
    · exact Q406980.fallback
    · exact Q402990.fallback
    · exact Q402990.fallback
    · exact Q406980.fallback
    · exact Q405720.fallback
    · exact Q408030.fallback
    · exact Q404040.fallback
    · exact Q404670.fallback
    · exact Q404670.fallback
    · exact Q408870.fallback
    · exact Q408030.fallback
    · exact Q402990.fallback
    · exact Q403410.fallback
    · exact Q406770.fallback
    · exact Q407550.fallback
    · exact Q403260.fallback
    · exact Q409530.fallback
    · exact Q407550.fallback
    · exact Q402270.fallback
    · exact Q403260.fallback
    · exact Q402270.fallback
    · exact Q408870.fallback
    · exact Q409530.fallback
    · exact Q404430.fallback
    · exact Q407550.fallback
    · exact Q404040.fallback
    · exact Q403260.fallback
    · exact Q404430.fallback
    · exact Q406770.fallback
    · exact Q406980.fallback
    · exact Q404430.fallback
    · exact Q409530.fallback
    · exact Q403410.fallback
    · exact Q406410.fallback
    · exact Q406410.fallback
    · exact Q402990.fallback
    · exact Q406410.fallback
    · exact Q402270.fallback
    · exact Q408030.fallback
    · exact Q404670.fallback
    · exact Q408408.fallback
    · exact Q402402.fallback
    · exact Q408408.fallback
    · exact Q403788.fallback
    · exact Q403788.fallback
    · exact Q408870.fallback
    · exact Q402402.fallback
    · exact Q408408.fallback
    · exact Q404040.fallback
    · exact Q402402.fallback
    · exact Q406770.fallback
    · exact Q406980.fallback
    · exact Q403410.fallback
    · exact Q403788.fallback
    · exact Q402990.fallback
    · exact Q408030.fallback
    · exact Q404670.fallback
    · exact Q408408.fallback
    · exact Q407550.fallback
    · exact Q403260.fallback
    · exact Q402402.fallback
    · exact Q409530.fallback
    · exact Q403788.fallback
    · exact Q402270.fallback
    · exact Q404430.fallback
    · exact Q406410.fallback
    · exact Q404040.fallback
    · exact Q406980.fallback
    · exact Q407550.fallback
    · exact Q408408.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N333
namespace FM06.LowerSum2_334
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 334 = (11909992806213440526603021863103431072975346071221473004322397747242598719965979253600426063021309851521057720006049061902899343474834461928412647117/2809268690212051974031134177564746339840725346930572358496094959483931243539681572684148588614583728524924794989128629705462050576924160000000000000 : Rat) := by
  rw [ces_terms_cap 334 700 (by decide), primes_eq, entries_eq]
  exact s_0_335
end FM06.LowerSum2_334
namespace FM06.Lower.C2.N334
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 334 = base := by
  unfold coreData; simp only [show 334<NP by decide,ite_true,FM06.LowerSum2_334.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 410027≤q) (hi : q<417692) :
    sumDiv q (wList anchor) 0 ≤ 893088587015 ∨ Ankeny.Checker.checkGen q 334=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=893088587015) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q411180.fallback
    · exact Q413490.fallback
    · exact Q411180.fallback
    · exact Q413490.fallback
    · exact Q415800.fallback
    · exact Q417690.fallback
    · exact Q414960.fallback
    · exact Q412230.fallback
    · exact Q412230.fallback
    · exact Q414960.fallback
    · exact Q417690.fallback
    · exact Q410550.fallback
    · exact Q414120.fallback
    · exact Q410550.fallback
    · exact Q414120.fallback
    · exact Q417690.fallback
    · exact Q410970.fallback
    · exact Q410970.fallback
    · exact Q414960.fallback
    · exact Q415380.fallback
    · exact Q414120.fallback
    · exact Q411810.fallback
    · exact Q415380.fallback
    · exact Q411810.fallback
    · exact Q411180.fallback
    · exact Q410970.fallback
    · exact Q412230.fallback
    · exact Q413490.fallback
    · exact Q416130.fallback
    · exact Q415140.fallback
    · exact Q411510.fallback
    · exact Q415140.fallback
    · exact Q411510.fallback
    · exact Q411180.fallback
    · exact Q416130.fallback
    · exact Q413490.fallback
    · exact Q411060.fallback
    · exact Q414960.fallback
    · exact Q411060.fallback
    · exact Q416130.fallback
    · exact Q412230.fallback
    · exact Q416670.fallback
    · exact Q410550.fallback
    · exact Q414120.fallback
    · exact Q411060.fallback
    · exact Q415140.fallback
    · exact Q416670.fallback
    · exact Q416670.fallback
    · exact Q410970.fallback
    · exact Q415380.fallback
    · exact Q411510.fallback
    · exact Q411810.fallback
    · exact Q414414.fallback
    · exact Q416262.fallback
    · exact Q412566.fallback
    · exact Q414414.fallback
    · exact Q415338.fallback
    · exact Q415338.fallback
    · exact Q412566.fallback
    · exact Q416262.fallback
    · exact Q411180.fallback
    · exact Q417690.fallback
    · exact Q414960.fallback
    · exact Q414414.fallback
    · exact Q412230.fallback
    · exact Q410550.fallback
    · exact Q414120.fallback
    · exact Q416262.fallback
    · exact Q412566.fallback
    · exact Q410970.fallback
    · exact Q415380.fallback
    · exact Q415338.fallback
    · exact Q411810.fallback
    · exact Q414414.fallback
    · exact Q416130.fallback
    · exact Q415140.fallback
    · exact Q416262.fallback
    · exact Q412566.fallback
    · exact Q415338.fallback
    · exact Q411510.fallback
    · exact Q411060.fallback
    · exact Q416670.fallback
    · exact Q415338.fallback
    · exact Q417690.fallback
    · exact Q414960.fallback
    · exact Q410550.fallback
    · exact Q414120.fallback
    · exact Q414414.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N334
