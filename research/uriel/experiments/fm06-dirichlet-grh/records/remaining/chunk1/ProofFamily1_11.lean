import LowerUnified
import NumericFamily1_11
import RemainingLift1_11
namespace FM06.LowerSum1_299
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 299 = (924946854599613982392614286673459728275759062851644687595259572112977345129547633979512164450573033109729505006909771456292943106192699/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 299 700 (by decide), primes_eq, entries_eq]
  exact s_0_300
end FM06.LowerSum1_299
namespace FM06.Lower.C1.N299
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 299 = base := by
  unfold coreData; simp only [show 299<NP by decide,ite_true,FM06.LowerSum1_299.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 204470≤q) (hi : q<208695) :
    sumDiv q (wList anchor) 0 ≤ 816096236967 ∨ Ankeny.Checker.checkGen q 299=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=816096236967) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q205590.fallback
    · exact Q205590.fallback
    · exact Q207900.fallback
    · exact Q207480.fallback
    · exact Q204750.fallback
    · exact Q207480.fallback
    · exact Q207060.fallback
    · exact Q207480.fallback
    · exact Q207690.fallback
    · exact Q207060.fallback
    · exact Q208320.fallback
    · exact Q206640.fallback
    · exact Q207690.fallback
    · exact Q207270.fallback
    · exact Q204960.fallback
    · exact Q205590.fallback
    · exact Q206010.fallback
    · exact Q205380.fallback
    · exact Q205920.fallback
    · exact Q207570.fallback
    · exact Q206910.fallback
    · exact Q204930.fallback
    · exact Q204600.fallback
    · exact Q207570.fallback
    · exact Q205590.fallback
    · exact Q205530.fallback
    · exact Q207480.fallback
    · exact Q206310.fallback
    · exact Q205530.fallback
    · exact Q207060.fallback
    · exact Q205530.fallback
    · exact Q207570.fallback
    · exact Q207690.fallback
    · exact Q206010.fallback
    · exact Q205590.fallback
    · exact Q207480.fallback
    · exact Q207060.fallback
    · exact Q207690.fallback
    · exact Q205590.fallback
    · exact Q207570.fallback
    · exact Q205530.fallback
    · exact Q207060.fallback
    · exact Q207570.fallback
    · exact Q207690.fallback
    · exact Q207480.fallback
    · exact Q207060.fallback
    · exact Q207690.fallback
    · exact Q207570.fallback
    · exact Q205530.fallback
    · exact Q206310.fallback
    · exact Q207480.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N299
namespace FM06.LowerSum1_300
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 300 = (3702775880326418091424338066639855369189258807020110759053380720539290428900163628208715058883223097306984950180762659639985502729023821/895906981441480268018229131700264516537559073999670083112996465979219935139228918328368282718824163968620479885425252846080000000000000 : Rat) := by
  rw [ces_terms_cap 300 700 (by decide), primes_eq, entries_eq]
  exact s_0_301
end FM06.LowerSum1_300
namespace FM06.Lower.C1.N300
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 300 = base := by
  unfold coreData; simp only [show 300<NP by decide,ite_true,FM06.LowerSum1_300.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 208695≤q) (hi : q<213006) :
    sumDiv q (wList anchor) 0 ≤ 818326035484 ∨ Ankeny.Checker.checkGen q 300=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=818326035484) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q210210.fallback
    · exact Q212520.fallback
    · exact Q210210.fallback
    · exact Q212520.fallback
    · exact Q210210.fallback
    · exact Q212940.fallback
    · exact Q210630.fallback
    · exact Q211470.fallback
    · exact Q212520.fallback
    · exact Q209790.fallback
    · exact Q211470.fallback
    · exact Q210630.fallback
    · exact Q211050.fallback
    · exact Q208740.fallback
    · exact Q209160.fallback
    · exact Q212100.fallback
    · exact Q210210.fallback
    · exact Q212520.fallback
    · exact Q210540.fallback
    · exact Q212850.fallback
    · exact Q212160.fallback
    · exact Q210630.fallback
    · exact Q211470.fallback
    · exact Q210210.fallback
    · exact Q212058.fallback
    · exact Q210672.fallback
    · exact Q212520.fallback
    · exact Q210630.fallback
    · exact Q211470.fallback
    · exact Q210630.fallback
    · exact Q211050.fallback
    · exact Q212100.fallback
    · exact Q210630.fallback
    · exact Q211470.fallback
    · exact Q210210.fallback
    · exact Q212520.fallback
    · exact Q210630.fallback
    · exact Q211470.fallback
    · exact Q210540.fallback
    · exact Q210672.fallback
    · exact Q210210.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N300
