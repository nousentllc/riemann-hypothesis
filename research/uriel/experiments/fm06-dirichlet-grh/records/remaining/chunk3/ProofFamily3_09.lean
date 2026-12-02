import LowerUnified
import NumericFamily3_09
import RemainingLift3_09
namespace FM06.LowerSum3_364
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 364 = (16712814757400791768815599779642881467735813844479446989868469412207363709623258446557534415633910824786228239252461414400394054713748848914068230422547375145280059/3864816442504534898966548596172715982648455265802706594489484165325485572456167816320163058049906259330301903253003937065334941055868194729431223864320000000000000 : Rat) := by
  rw [ces_terms_cap 364 700 (by decide), primes_eq, entries_eq]
  exact s_0_365
end FM06.LowerSum3_364
namespace FM06.Lower.C3.N364
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 364 = base := by
  unfold coreData; simp only [show 364<NP by decide,ite_true,FM06.LowerSum3_364.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 723355≤q) (hi : q<736886) :
    sumDiv q (wList anchor) 0 ≤ 957744217408 ∨ Ankeny.Checker.checkGen q 364=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=957744217408) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q734580.fallback
    · exact Q729960.fallback
    · exact Q725340.fallback
    · exact Q732270.fallback
    · exact Q726180.fallback
    · exact Q723450.fallback
    · exact Q731640.fallback
    · exact Q728910.fallback
    · exact Q734370.fallback
    · exact Q724710.fallback
    · exact Q731850.fallback
    · exact Q735420.fallback
    · exact Q734160.fallback
    · exact Q730170.fallback
    · exact Q730380.fallback
    · exact Q731850.fallback
    · exact Q730380.fallback
    · exact Q730170.fallback
    · exact Q731640.fallback
    · exact Q729960.fallback
    · exact Q728910.fallback
    · exact Q735420.fallback
    · exact Q725340.fallback
    · exact Q729300.fallback
    · exact Q733590.fallback
    · exact Q723690.fallback
    · exact Q727320.fallback
    · exact Q727320.fallback
    · exact Q723690.fallback
    · exact Q734580.fallback
    · exact Q729960.fallback
    · exact Q735930.fallback
    · exact Q735930.fallback
    · exact Q723450.fallback
    · exact Q731640.fallback
    · exact Q728910.fallback
    · exact Q724710.fallback
    · exact Q735930.fallback
    · exact Q731850.fallback
    · exact Q723690.fallback
    · exact Q734160.fallback
    · exact Q727320.fallback
    · exact Q730170.fallback
    · exact Q730380.fallback
    · exact Q734580.fallback
    · exact Q729960.fallback
    · exact Q723450.fallback
    · exact Q731640.fallback
    · exact Q724710.fallback
    · exact Q731850.fallback
    · exact Q734160.fallback
    · exact Q730170.fallback
    · exact Q730380.fallback
    · exact Q729300.fallback
    · exact Q733590.fallback
    · exact Q723690.fallback
    · exact Q727320.fallback
    · exact Q735930.fallback
    · exact Q726180.fallback
    · exact Q729300.fallback
    · exact Q733590.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N364
namespace FM06.LowerSum3_365
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 365 = (2090418664507046459289913911414596336579788000632770136983232954803118531748815282375850387844687775595438346098235821569216835871555003079376932965743571377937173/483102055313066862370818574521589497831056908225338324311185520665685696557020977040020382256238282416287737906625492133166867631983524341178902983040000000000000 : Rat) := by
  rw [ces_terms_cap 365 700 (by decide), primes_eq, entries_eq]
  exact s_0_366
end FM06.LowerSum3_365
namespace FM06.Lower.C3.N365
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 365 = base := by
  unfold coreData; simp only [show 365<NP by decide,ite_true,FM06.LowerSum3_365.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 736886≤q) (hi : q<750670) :
    sumDiv q (wList anchor) 0 ≤ 959802558351 ∨ Ankeny.Checker.checkGen q 365=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=959802558351) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q746130.fallback
    · exact Q746130.fallback
    · exact Q743820.fallback
    · exact Q736890.fallback
    · exact Q741510.fallback
    · exact Q742560.fallback
    · exact Q748020.fallback
    · exact Q739830.fallback
    · exact Q746130.fallback
    · exact Q738990.fallback
    · exact Q742140.fallback
    · exact Q738150.fallback
    · exact Q750120.fallback
    · exact Q748650.fallback
    · exact Q749070.fallback
    · exact Q742980.fallback
    · exact Q740460.fallback
    · exact Q742980.fallback
    · exact Q741510.fallback
    · exact Q748020.fallback
    · exact Q746460.fallback
    · exact Q737880.fallback
    · exact Q746130.fallback
    · exact Q743820.fallback
    · exact Q737880.fallback
    · exact Q741510.fallback
    · exact Q746460.fallback
    · exact Q737880.fallback
    · exact Q746130.fallback
    · exact Q738990.fallback
    · exact Q742140.fallback
    · exact Q738150.fallback
    · exact Q750120.fallback
    · exact Q748650.fallback
    · exact Q749070.fallback
    · exact Q742980.fallback
    · exact Q740460.fallback
    · exact Q744744.fallback
    · exact Q746130.fallback
    · exact Q743820.fallback
    · exact Q744744.fallback
    · exact Q742560.fallback
    · exact Q744744.fallback
    · exact Q746130.fallback
    · exact Q738990.fallback
    · exact Q742140.fallback
    · exact Q738150.fallback
    · exact Q750120.fallback
    · exact Q748650.fallback
    · exact Q749070.fallback
    · exact Q740460.fallback
    · exact Q746460.fallback
    · exact Q744744.fallback
    · exact Q737880.fallback
    · exact Q746130.fallback
    · exact Q746130.fallback
    · exact Q746130.fallback
    · exact Q743820.fallback
    · exact Q736890.fallback
    · exact Q742560.fallback
    · exact Q746130.fallback
    · exact Q738990.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N365
