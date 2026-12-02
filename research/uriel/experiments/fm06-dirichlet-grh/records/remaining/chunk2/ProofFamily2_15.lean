import LowerUnified
import NumericFamily2_15
import RemainingLift2_15
namespace FM06.LowerSum2_341
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 341 = (1008235858806841512403831133580509272638089137347671224271801618171726058360391440249472311727164981913191913879729195469549974983693326452237609270451/236680887150365378812123054459829879131581110478900721203296000336521207268218172498639518590778679128224913977834087052685177761105860480000000000000 : Rat) := by
  rw [ces_terms_cap 341 700 (by decide), primes_eq, entries_eq]
  exact s_0_342
end FM06.LowerSum2_341
namespace FM06.Lower.C2.N341
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 341 = base := by
  unfold coreData; simp only [show 341<NP by decide,ite_true,FM06.LowerSum2_341.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 469075≤q) (hi : q<478312) :
    sumDiv q (wList anchor) 0 ≤ 908130011337 ∨ Ankeny.Checker.checkGen q 341=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=908130011337) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q471240.fallback
    · exact Q478170.fallback
    · exact Q473550.fallback
    · exact Q475860.fallback
    · exact Q471240.fallback
    · exact Q473550.fallback
    · exact Q475860.fallback
    · exact Q478170.fallback
    · exact Q475020.fallback
    · exact Q469560.fallback
    · exact Q472290.fallback
    · exact Q469560.fallback
    · exact Q472290.fallback
    · exact Q475020.fallback
    · exact Q477750.fallback
    · exact Q474810.fallback
    · exact Q471240.fallback
    · exact Q474810.fallback
    · exact Q470820.fallback
    · exact Q475020.fallback
    · exact Q475230.fallback
    · exact Q473970.fallback
    · exact Q473550.fallback
    · exact Q469560.fallback
    · exact Q470820.fallback
    · exact Q473970.fallback
    · exact Q475230.fallback
    · exact Q475860.fallback
    · exact Q472290.fallback
    · exact Q476190.fallback
    · exact Q470580.fallback
    · exact Q470580.fallback
    · exact Q476190.fallback
    · exact Q473550.fallback
    · exact Q475860.fallback
    · exact Q470730.fallback
    · exact Q475410.fallback
    · exact Q475020.fallback
    · exact Q476190.fallback
    · exact Q469560.fallback
    · exact Q475410.fallback
    · exact Q470730.fallback
    · exact Q472290.fallback
    · exact Q474810.fallback
    · exact Q470730.fallback
    · exact Q470820.fallback
    · exact Q470580.fallback
    · exact Q475410.fallback
    · exact Q475230.fallback
    · exact Q473970.fallback
    · exact Q474474.fallback
    · exact Q471240.fallback
    · exact Q478170.fallback
    · exact Q473550.fallback
    · exact Q474474.fallback
    · exact Q475860.fallback
    · exact Q477204.fallback
    · exact Q477204.fallback
    · exact Q475020.fallback
    · exact Q469560.fallback
    · exact Q474474.fallback
    · exact Q474810.fallback
    · exact Q477204.fallback
    · exact Q470820.fallback
    · exact Q475230.fallback
    · exact Q473970.fallback
    · exact Q476190.fallback
    · exact Q474474.fallback
    · exact Q470580.fallback
    · exact Q477204.fallback
    · exact Q475410.fallback
    · exact Q471240.fallback
    · exact Q478170.fallback
    · exact Q473550.fallback
    · exact Q475020.fallback
    · exact Q474810.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N341
namespace FM06.LowerSum2_342
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 342 = (4035653204196047527457375267024102182683089726510468574591195193785067031420961914998355985857959760561540754530532095856574110475361570291670811977179/946723548601461515248492217839319516526324441915602884813184001346084829072872689994558074363114716512899655911336348210740711044423441920000000000000 : Rat) := by
  rw [ces_terms_cap 342 700 (by decide), primes_eq, entries_eq]
  exact s_0_343
end FM06.LowerSum2_342
namespace FM06.Lower.C2.N342
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 342 = base := by
  unfold coreData; simp only [show 342<NP by decide,ite_true,FM06.LowerSum2_342.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 478312≤q) (hi : q<487256) :
    sumDiv q (wList anchor) 0 ≤ 910397042327 ∨ Ankeny.Checker.checkGen q 342=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=910397042327) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q480480.fallback
    · exact Q482790.fallback
    · exact Q480480.fallback
    · exact Q482790.fallback
    · exact Q485100.fallback
    · exact Q483210.fallback
    · exact Q485940.fallback
    · exact Q480480.fallback
    · exact Q483210.fallback
    · exact Q485940.fallback
    · exact Q478380.fallback
    · exact Q478380.fallback
    · exact Q481950.fallback
    · exact Q485520.fallback
    · exact Q486780.fallback
    · exact Q481110.fallback
    · exact Q481740.fallback
    · exact Q481740.fallback
    · exact Q478590.fallback
    · exact Q478590.fallback
    · exact Q483210.fallback
    · exact Q486780.fallback
    · exact Q478380.fallback
    · exact Q481110.fallback
    · exact Q485940.fallback
    · exact Q484770.fallback
    · exact Q482460.fallback
    · exact Q482790.fallback
    · exact Q480810.fallback
    · exact Q482460.fallback
    · exact Q480810.fallback
    · exact Q484770.fallback
    · exact Q483990.fallback
    · exact Q486330.fallback
    · exact Q486330.fallback
    · exact Q483210.fallback
    · exact Q483990.fallback
    · exact Q485940.fallback
    · exact Q484770.fallback
    · exact Q480930.fallback
    · exact Q480930.fallback
    · exact Q482460.fallback
    · exact Q478380.fallback
    · exact Q483990.fallback
    · exact Q485070.fallback
    · exact Q485070.fallback
    · exact Q486780.fallback
    · exact Q485070.fallback
    · exact Q480930.fallback
    · exact Q486330.fallback
    · exact Q481110.fallback
    · exact Q481740.fallback
    · exact Q480810.fallback
    · exact Q478590.fallback
    · exact Q486948.fallback
    · exact Q479094.fallback
    · exact Q482790.fallback
    · exact Q486948.fallback
    · exact Q479094.fallback
    · exact Q483210.fallback
    · exact Q485940.fallback
    · exact Q486948.fallback
    · exact Q479094.fallback
    · exact Q478380.fallback
    · exact Q486780.fallback
    · exact Q481740.fallback
    · exact Q478590.fallback
    · exact Q486948.fallback
    · exact Q482460.fallback
    · exact Q479094.fallback
    · exact Q480810.fallback
    · exact Q486330.fallback
    · exact Q480930.fallback
    · exact Q485070.fallback
    · exact Q480480.fallback
    · exact Q482790.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N342
