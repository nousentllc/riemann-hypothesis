import LowerUnified
import NumericFamily3_07
import RemainingLift3_07
namespace FM06.LowerSum3_360
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 360 = (877377832372158713358090960010869638503318493128932704261494682998589334561401030989939480536188229155295491859601574689604063510926117097873656425433841941912511/203411391710764994682449926114353472770971329779089820762604429753972924866114095595798055686837171543700100171210733529754470581887799722601643361280000000000000 : Rat) := by
  rw [ces_terms_cap 360 700 (by decide), primes_eq, entries_eq]
  exact s_0_361
end FM06.LowerSum3_360
namespace FM06.Lower.C3.N360
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 360 = base := by
  unfold coreData; simp only [show 360<NP by decide,ite_true,FM06.LowerSum3_360.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 671670≤q) (hi : q<684233) :
    sumDiv q (wList anchor) 0 ≤ 949080134237 ∨ Ankeny.Checker.checkGen q 360=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=949080134237) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q683760.fallback
    · exact Q681450.fallback
    · exact Q674520.fallback
    · exact Q672210.fallback
    · exact Q676830.fallback
    · exact Q674310.fallback
    · exact Q677040.fallback
    · exact Q679770.fallback
    · exact Q678300.fallback
    · exact Q681870.fallback
    · exact Q681030.fallback
    · exact Q675990.fallback
    · exact Q681030.fallback
    · exact Q681450.fallback
    · exact Q674520.fallback
    · exact Q679770.fallback
    · exact Q672210.fallback
    · exact Q681870.fallback
    · exact Q682110.fallback
    · exact Q677820.fallback
    · exact Q683760.fallback
    · exact Q682110.fallback
    · exact Q681450.fallback
    · exact Q674520.fallback
    · exact Q677820.fallback
    · exact Q672210.fallback
    · exact Q681720.fallback
    · exact Q677040.fallback
    · exact Q682110.fallback
    · exact Q677820.fallback
    · exact Q679770.fallback
    · exact Q678300.fallback
    · exact Q681720.fallback
    · exact Q681030.fallback
    · exact Q675990.fallback
    · exact Q683298.fallback
    · exact Q683298.fallback
    · exact Q683760.fallback
    · exact Q681450.fallback
    · exact Q674520.fallback
    · exact Q672210.fallback
    · exact Q674310.fallback
    · exact Q677040.fallback
    · exact Q679770.fallback
    · exact Q678300.fallback
    · exact Q683298.fallback
    · exact Q681030.fallback
    · exact Q675990.fallback
    · exact Q682110.fallback
    · exact Q683298.fallback
    · exact Q681720.fallback
    · exact Q674310.fallback
    · exact Q678300.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N360
namespace FM06.LowerSum3_361
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 361 = (2085107612774870440448707553728591242584626756239268842546873538815305825170305548675665066358555833335425347829306794466978622378253634710367524485912497555678023/483102055313066862370818574521589497831056908225338324311185520665685696557020977040020382256238282416287737906625492133166867631983524341178902983040000000000000 : Rat) := by
  rw [ces_terms_cap 361 700 (by decide), primes_eq, entries_eq]
  exact s_0_362
end FM06.LowerSum3_361
namespace FM06.Lower.C3.N361
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 361 = base := by
  unfold coreData; simp only [show 361<NP by decide,ite_true,FM06.LowerSum3_361.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 684233≤q) (hi : q<697033) :
    sumDiv q (wList anchor) 0 ≤ 951272270755 ∨ Ankeny.Checker.checkGen q 361=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=951272270755) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q690690.fallback
    · exact Q690690.fallback
    · exact Q695310.fallback
    · exact Q688380.fallback
    · exact Q696150.fallback
    · exact Q690690.fallback
    · exact Q693420.fallback
    · exact Q685230.fallback
    · exact Q692580.fallback
    · exact Q689010.fallback
    · exact Q694260.fallback
    · exact Q686280.fallback
    · exact Q690270.fallback
    · exact Q685860.fallback
    · exact Q690060.fallback
    · exact Q690060.fallback
    · exact Q685860.fallback
    · exact Q692580.fallback
    · exact Q693420.fallback
    · exact Q688380.fallback
    · exact Q690270.fallback
    · exact Q689010.fallback
    · exact Q690690.fallback
    · exact Q695640.fallback
    · exact Q690030.fallback
    · exact Q684420.fallback
    · exact Q695970.fallback
    · exact Q690690.fallback
    · exact Q695970.fallback
    · exact Q690030.fallback
    · exact Q695310.fallback
    · exact Q684420.fallback
    · exact Q688380.fallback
    · exact Q689130.fallback
    · exact Q690690.fallback
    · exact Q689130.fallback
    · exact Q693420.fallback
    · exact Q695640.fallback
    · exact Q690030.fallback
    · exact Q684420.fallback
    · exact Q692580.fallback
    · exact Q694260.fallback
    · exact Q689130.fallback
    · exact Q695970.fallback
    · exact Q686280.fallback
    · exact Q685860.fallback
    · exact Q690060.fallback
    · exact Q684684.fallback
    · exact Q690690.fallback
    · exact Q696696.fallback
    · exact Q690690.fallback
    · exact Q696696.fallback
    · exact Q695310.fallback
    · exact Q690690.fallback
    · exact Q696696.fallback
    · exact Q694260.fallback
    · exact Q686280.fallback
    · exact Q690060.fallback
    · exact Q684684.fallback
    · exact Q690690.fallback
    · exact Q696696.fallback
    · exact Q695640.fallback
    · exact Q690030.fallback
    · exact Q695970.fallback
    · exact Q689130.fallback
    · exact Q690690.fallback
    · exact Q690690.fallback
    · exact Q696150.fallback
    · exact Q690690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N361
