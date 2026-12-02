import LowerUnified
import NumericFamily2_13
import RemainingLift2_13
namespace FM06.LowerSum2_337
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 337 = (1005485885550790873169465108108383867567730838905635563422056387858456987413941930848405176057549127744644733280404455467757749449921259825856694688201/236680887150365378812123054459829879131581110478900721203296000336521207268218172498639518590778679128224913977834087052685177761105860480000000000000 : Rat) := by
  rw [ces_terms_cap 337 700 (by decide), primes_eq, entries_eq]
  exact s_0_338
end FM06.LowerSum2_337
namespace FM06.Lower.C2.N337
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 337 = base := by
  unfold coreData; simp only [show 337<NP by decide,ite_true,FM06.LowerSum2_337.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 434302≤q) (hi : q<442854) :
    sumDiv q (wList anchor) 0 ≤ 899512049988 ∨ Ankeny.Checker.checkGen q 337=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=899512049988) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q438900.fallback
    · exact Q441210.fallback
    · exact Q436590.fallback
    · exact Q438900.fallback
    · exact Q441210.fallback
    · exact Q439530.fallback
    · exact Q436800.fallback
    · exact Q439530.fallback
    · exact Q442260.fallback
    · exact Q442680.fallback
    · exact Q439110.fallback
    · exact Q435540.fallback
    · exact Q435540.fallback
    · exact Q439110.fallback
    · exact Q442680.fallback
    · exact Q434910.fallback
    · exact Q434910.fallback
    · exact Q438900.fallback
    · exact Q436170.fallback
    · exact Q439110.fallback
    · exact Q435540.fallback
    · exact Q436170.fallback
    · exact Q434910.fallback
    · exact Q441210.fallback
    · exact Q437580.fallback
    · exact Q441870.fallback
    · exact Q437580.fallback
    · exact Q438900.fallback
    · exact Q440220.fallback
    · exact Q440220.fallback
    · exact Q439890.fallback
    · exact Q439890.fallback
    · exact Q441870.fallback
    · exact Q441210.fallback
    · exact Q437580.fallback
    · exact Q437190.fallback
    · exact Q439530.fallback
    · exact Q437190.fallback
    · exact Q441870.fallback
    · exact Q442680.fallback
    · exact Q439110.fallback
    · exact Q435540.fallback
    · exact Q437190.fallback
    · exact Q434910.fallback
    · exact Q440220.fallback
    · exact Q439890.fallback
    · exact Q436170.fallback
    · exact Q438438.fallback
    · exact Q438900.fallback
    · exact Q435666.fallback
    · exact Q435666.fallback
    · exact Q438438.fallback
    · exact Q436254.fallback
    · exact Q439530.fallback
    · exact Q436254.fallback
    · exact Q438438.fallback
    · exact Q442680.fallback
    · exact Q439110.fallback
    · exact Q436254.fallback
    · exact Q435540.fallback
    · exact Q435666.fallback
    · exact Q436170.fallback
    · exact Q437580.fallback
    · exact Q438438.fallback
    · exact Q440220.fallback
    · exact Q435666.fallback
    · exact Q439890.fallback
    · exact Q436254.fallback
    · exact Q437190.fallback
    · exact Q438900.fallback
    · exact Q439530.fallback
    · exact Q442680.fallback
    · exact Q437580.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N337
namespace FM06.LowerSum2_338
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 338 = (4024717923505865468946851008427602816806403177423530893776282129945143787504108796487596719802205405272882449643421775541478183915117804746018174825429/946723548601461515248492217839319516526324441915602884813184001346084829072872689994558074363114716512899655911336348210740711044423441920000000000000 : Rat) := by
  rw [ces_terms_cap 338 700 (by decide), primes_eq, entries_eq]
  exact s_0_339
end FM06.LowerSum2_338
namespace FM06.Lower.C2.N338
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 338 = base := by
  unfold coreData; simp only [show 338<NP by decide,ite_true,FM06.LowerSum2_338.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 442854≤q) (hi : q<451574) :
    sumDiv q (wList anchor) 0 ≤ 901643760791 ∨ Ankeny.Checker.checkGen q 338=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=901643760791) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q450450.fallback
    · exact Q448140.fallback
    · exact Q445830.fallback
    · exact Q443520.fallback
    · exact Q445830.fallback
    · exact Q448140.fallback
    · exact Q450450.fallback
    · exact Q447720.fallback
    · exact Q444990.fallback
    · exact Q444990.fallback
    · exact Q447720.fallback
    · exact Q450450.fallback
    · exact Q446250.fallback
    · exact Q449820.fallback
    · exact Q442890.fallback
    · exact Q450870.fallback
    · exact Q442890.fallback
    · exact Q446880.fallback
    · exact Q450870.fallback
    · exact Q449190.fallback
    · exact Q450660.fallback
    · exact Q444570.fallback
    · exact Q449190.fallback
    · exact Q447720.fallback
    · exact Q444570.fallback
    · exact Q448140.fallback
    · exact Q450870.fallback
    · exact Q444990.fallback
    · exact Q445830.fallback
    · exact Q443190.fallback
    · exact Q445170.fallback
    · exact Q447810.fallback
    · exact Q449790.fallback
    · exact Q449790.fallback
    · exact Q447810.fallback
    · exact Q445170.fallback
    · exact Q443190.fallback
    · exact Q448140.fallback
    · exact Q445830.fallback
    · exact Q444210.fallback
    · exact Q447330.fallback
    · exact Q447330.fallback
    · exact Q447720.fallback
    · exact Q444210.fallback
    · exact Q444990.fallback
    · exact Q445740.fallback
    · exact Q445740.fallback
    · exact Q444210.fallback
    · exact Q443190.fallback
    · exact Q445740.fallback
    · exact Q442890.fallback
    · exact Q445170.fallback
    · exact Q450870.fallback
    · exact Q449190.fallback
    · exact Q447810.fallback
    · exact Q450660.fallback
    · exact Q449790.fallback
    · exact Q444570.fallback
    · exact Q447330.fallback
    · exact Q444444.fallback
    · exact Q447678.fallback
    · exact Q447678.fallback
    · exact Q444444.fallback
    · exact Q448140.fallback
    · exact Q446082.fallback
    · exact Q444444.fallback
    · exact Q447720.fallback
    · exact Q446082.fallback
    · exact Q447678.fallback
    · exact Q442890.fallback
    · exact Q446082.fallback
    · exact Q449190.fallback
    · exact Q450660.fallback
    · exact Q444570.fallback
    · exact Q444444.fallback
    · exact Q447678.fallback
    · exact Q445170.fallback
    · exact Q447810.fallback
    · exact Q449790.fallback
    · exact Q444210.fallback
    · exact Q446082.fallback
    · exact Q447330.fallback
    · exact Q445740.fallback
    · exact Q450450.fallback
    · exact Q447678.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N338
