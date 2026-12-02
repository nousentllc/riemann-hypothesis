import LowerUnified
import NumericFamily1_17
import RemainingLift1_17
namespace FM06.LowerSum1_311
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 311 = (89141993356626587080796275647850452727948801687398974103286838265304678753904862470262722202454562311926552918872720325345894572239820714923/21384627716772052887394115701836538811364131927066625131344890895574495436822039858809404632286293675807994389505186716496295040000000000000 : Rat) := by
  rw [ces_terms_cap 311 700 (by decide), primes_eq, entries_eq]
  exact s_0_312
end FM06.LowerSum1_311
namespace FM06.Lower.C1.N311
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 311 = base := by
  unfold coreData; simp only [show 311<NP by decide,ite_true,FM06.LowerSum1_311.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 260586≤q) (hi : q<262144) :
    sumDiv q (wList anchor) 0 ≤ 844250509760 ∨ Ankeny.Checker.checkGen q 311=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=844250509760) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q261030.fallback
    · exact Q262080.fallback
    · exact Q260610.fallback
    · exact Q260820.fallback
    · exact Q261870.fallback
    · exact Q261870.fallback
    · exact Q260610.fallback
    · exact Q261030.fallback
    · exact Q261690.fallback
    · exact Q261690.fallback
    · exact Q261030.fallback
    · exact Q261690.fallback
    · exact Q260610.fallback
    · exact Q261870.fallback
    · exact Q261870.fallback
    · exact Q261690.fallback
    · exact Q260610.fallback
    · exact Q261030.fallback
    · exact Q260610.fallback
    · exact Q261870.fallback
    · exact Q261870.fallback
    · exact Q260610.fallback
    · exact Q261690.fallback
    · exact Q261690.fallback
    · exact Q260820.fallback
    · exact Q261870.fallback
    · exact Q261690.fallback
    · exact Q261030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N311
