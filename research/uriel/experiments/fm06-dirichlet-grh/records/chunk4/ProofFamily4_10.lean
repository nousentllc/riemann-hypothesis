import LowerUnified
import NumericFamily4_10
import SeedProof4_06
namespace FM06.LowerSum4_404
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 404 = (21060065707744511501316192807452732609682121260404486579814114123998412903891089437095024465810486731164653484270965254555472055884968372144625122302658248891603420508168460051843289/4755829022623976173705272948205880913837644462703162726458935365487587903316949454668765455448558170566021032038190736250048004839863764701095473453135233358994647454720000000000000 : Rat) := by
  rw [ces_terms_cap 404 700 (by decide), primes_eq, entries_eq]
  exact s_0_405
end FM06.LowerSum4_404
namespace FM06.Lower.C4.N404
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 404 = base := by
  unfold coreData; simp only [show 404<NP by decide,ite_true,FM06.LowerSum4_404.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1488416≤q) (hi : q<1514788) :
    sumDiv q (wList anchor) 0 ≤ 1042853651299 ∨ Ankeny.Checker.checkGen q 404=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1042853651299) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1501500.fallback
    · exact Q1492260.fallback
    · exact Q1492260.fallback
    · exact Q1503810.fallback
    · exact Q1489950.fallback
    · exact Q1504230.fallback
    · exact Q1506960.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1504230.fallback
    · exact Q1492260.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N404
namespace FM06.LowerSum4_405
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 405 = (877991774568491478532325970909690095108177387177648562823089194178945866565381115135529803587403469960099470594547622629431118018247140632078760998348583697655723927071562098552961/198159542609332340571053039508578371409901852612631780269122306895316162638206227277865227310356590440250876334924614010418666868327656862545644727213968056624776977280000000000000 : Rat) := by
  rw [ces_terms_cap 405 700 (by decide), primes_eq, entries_eq]
  exact s_0_406
end FM06.LowerSum4_405
namespace FM06.Lower.C4.N405
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 405 = base := by
  unfold coreData; simp only [show 405<NP by decide,ite_true,FM06.LowerSum4_405.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1514788≤q) (hi : q<1541629) :
    sumDiv q (wList anchor) 0 ≤ 1044980911103 ∨ Ankeny.Checker.checkGen q 405=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1044980911103) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1531530.fallback
    · exact Q1531530.fallback
    · exact Q1536150.fallback
    · exact Q1540770.fallback
    · exact Q1540770.fallback
    · exact Q1538460.fallback
    · exact Q1515360.fallback
    · exact Q1519980.fallback
    · exact Q1531530.fallback
    · exact Q1523340.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
    · exact Q1540770.fallback
    · exact Q1519980.fallback
    · exact Q1540770.fallback
    · exact Q1531530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N405
