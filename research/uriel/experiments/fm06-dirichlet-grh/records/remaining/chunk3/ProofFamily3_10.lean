import LowerUnified
import NumericFamily3_10
import RemainingLift3_10
namespace FM06.LowerSum3_366
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 366 = (8366913154408829396727075031244854851598532355607730731789559549189524364904665538972710024210700914283023035690985304812135089582071908441038869735157393844632717/1932408221252267449483274298086357991324227632901353297244742082662742786228083908160081529024953129665150951626501968532667470527934097364715611932160000000000000 : Rat) := by
  rw [ces_terms_cap 366 700 (by decide), primes_eq, entries_eq]
  exact s_0_367
end FM06.LowerSum3_366
namespace FM06.Lower.C3.N366
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 366 = base := by
  unfold coreData; simp only [show 366<NP by decide,ite_true,FM06.LowerSum3_366.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 750670≤q) (hi : q<764712) :
    sumDiv q (wList anchor) 0 ≤ 961969203814 ∨ Ankeny.Checker.checkGen q 366=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=961969203814) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q750750.fallback
    · exact Q757680.fallback
    · exact Q759990.fallback
    · exact Q755370.fallback
    · exact Q753060.fallback
    · exact Q764610.fallback
    · exact Q753480.fallback
    · exact Q761670.fallback
    · exact Q758940.fallback
    · exact Q756210.fallback
    · exact Q756840.fallback
    · exact Q760410.fallback
    · exact Q763980.fallback
    · exact Q753270.fallback
    · exact Q763140.fallback
    · exact Q755160.fallback
    · exact Q757680.fallback
    · exact Q759990.fallback
    · exact Q756840.fallback
    · exact Q760410.fallback
    · exact Q763140.fallback
    · exact Q763980.fallback
    · exact Q755370.fallback
    · exact Q758940.fallback
    · exact Q753060.fallback
    · exact Q753270.fallback
    · exact Q759330.fallback
    · exact Q763620.fallback
    · exact Q757680.fallback
    · exact Q759990.fallback
    · exact Q759330.fallback
    · exact Q763620.fallback
    · exact Q755370.fallback
    · exact Q755820.fallback
    · exact Q762450.fallback
    · exact Q761670.fallback
    · exact Q759330.fallback
    · exact Q763620.fallback
    · exact Q755820.fallback
    · exact Q756840.fallback
    · exact Q760410.fallback
    · exact Q763140.fallback
    · exact Q755160.fallback
    · exact Q757680.fallback
    · exact Q759990.fallback
    · exact Q753480.fallback
    · exact Q761670.fallback
    · exact Q756840.fallback
    · exact Q755160.fallback
    · exact Q755820.fallback
    · exact Q762450.fallback
    · exact Q753480.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N366
namespace FM06.LowerSum3_367
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 367 = (384071147355871910980118076525740387495454400422626811959304684499272347344618107782410271433623614610729109602797117953928288150200791560368766314518699760310359533/88649227149947769245045208424711672851998942659349582511102543042153325318213349286843740144019724823388799905865777806436120210468976716606328697387840000000000000 : Rat) := by
  rw [ces_terms_cap 367 700 (by decide), primes_eq, entries_eq]
  exact s_0_368
end FM06.LowerSum3_367
namespace FM06.Lower.C3.N367
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 367 = base := by
  unfold coreData; simp only [show 367<NP by decide,ite_true,FM06.LowerSum3_367.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 764712≤q) (hi : q<779017) :
    sumDiv q (wList anchor) 0 ≤ 964046694014 ∨ Ankeny.Checker.checkGen q 367=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=964046694014) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q769230.fallback
    · exact Q773850.fallback
    · exact Q766920.fallback
    · exact Q771540.fallback
    · exact Q778470.fallback
    · exact Q778050.fallback
    · exact Q769860.fallback
    · exact Q775320.fallback
    · exact Q767130.fallback
    · exact Q772590.fallback
    · exact Q774690.fallback
    · exact Q767550.fallback
    · exact Q778260.fallback
    · exact Q774060.fallback
    · exact Q767970.fallback
    · exact Q768180.fallback
    · exact Q769860.fallback
    · exact Q767970.fallback
    · exact Q768180.fallback
    · exact Q773850.fallback
    · exact Q775320.fallback
    · exact Q766920.fallback
    · exact Q774060.fallback
    · exact Q778260.fallback
    · exact Q771540.fallback
    · exact Q774180.fallback
    · exact Q777480.fallback
    · exact Q771210.fallback
    · exact Q769230.fallback
    · exact Q771210.fallback
    · exact Q773850.fallback
    · exact Q766920.fallback
    · exact Q769080.fallback
    · exact Q769080.fallback
    · exact Q769860.fallback
    · exact Q775320.fallback
    · exact Q774180.fallback
    · exact Q769080.fallback
    · exact Q774690.fallback
    · exact Q767550.fallback
    · exact Q777480.fallback
    · exact Q771210.fallback
    · exact Q767970.fallback
    · exact Q768180.fallback
    · exact Q769230.fallback
    · exact Q773850.fallback
    · exact Q766920.fallback
    · exact Q769860.fallback
    · exact Q775320.fallback
    · exact Q774690.fallback
    · exact Q767550.fallback
    · exact Q767970.fallback
    · exact Q774180.fallback
    · exact Q777480.fallback
    · exact Q771210.fallback
    · exact Q769080.fallback
    · exact Q778050.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N367
