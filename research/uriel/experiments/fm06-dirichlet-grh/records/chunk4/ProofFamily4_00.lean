import LowerUnified
import NumericFamily4_00
import SeedProof4_00
namespace FM06.LowerSum4_384
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 384 = (10757854067277199220483060911400304195425803714692498476309045412242089152541721883672846344559759279701039688348209480464854482199571803182828564760836608108206638584469945531/2457489836951579233757710945331758267634815346591742126599379822826472520048398790720783637481410947163323245783059455219312776816056258285135089056291356517498880000000000000 : Rat) := by
  rw [ces_terms_cap 384 700 (by decide), primes_eq, entries_eq]
  exact s_0_385
end FM06.LowerSum4_384
namespace FM06.Lower.C4.N384
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 384 = base := by
  unfold coreData; simp only [show 384<NP by decide,ite_true,FM06.LowerSum4_384.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1048576≤q) (hi : q<1060930) :
    sumDiv q (wList anchor) 0 ≤ 1000482485883 ∨ Ankeny.Checker.checkGen q 384=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1000482485883) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1051050.fallback
    · exact Q1060290.fallback
    · exact Q1053360.fallback
    · exact Q1056510.fallback
    · exact Q1059240.fallback
    · exact Q1056720.fallback
    · exact Q1053150.fallback
    · exact Q1056510.fallback
    · exact Q1053150.fallback
    · exact Q1059240.fallback
    · exact Q1059630.fallback
    · exact Q1056510.fallback
    · exact Q1056720.fallback
    · exact Q1053150.fallback
    · exact Q1053360.fallback
    · exact Q1056510.fallback
    · exact Q1056720.fallback
    · exact Q1059630.fallback
    · exact Q1051050.fallback
    · exact Q1060290.fallback
    · exact Q1053360.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N384
namespace FM06.LowerSum4_385
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 385 = (42047921925705974641949706464767910028483043363811656611719395579151159449066586665543418346577613794661806928049057909098522720390145137032611239591962402144108508744233601/9599569675592106381866058380202180732948497447623992682028827432915908281439057776253061083911761512356731428840075996950440534437719758926308941626138111396480000000000000 : Rat) := by
  rw [ces_terms_cap 385 700 (by decide), primes_eq, entries_eq]
  exact s_0_386
end FM06.LowerSum4_385
namespace FM06.Lower.C4.N385
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 385 = base := by
  unfold coreData; simp only [show 385<NP by decide,ite_true,FM06.LowerSum4_385.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1060930≤q) (hi : q<1080785) :
    sumDiv q (wList anchor) 0 ≤ 1002607628532 ∨ Ankeny.Checker.checkGen q 385=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1002607628532) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1062600.fallback
    · exact Q1071840.fallback
    · exact Q1074150.fallback
    · exact Q1067430.fallback
    · exact Q1067430.fallback
    · exact Q1078350.fallback
    · exact Q1067430.fallback
    · exact Q1074570.fallback
    · exact Q1072260.fallback
    · exact Q1063920.fallback
    · exact Q1065900.fallback
    · exact Q1067430.fallback
    · exact Q1078350.fallback
    · exact Q1074570.fallback
    · exact Q1072260.fallback
    · exact Q1071840.fallback
    · exact Q1074150.fallback
    · exact Q1067430.fallback
    · exact Q1067430.fallback
    · exact Q1074570.fallback
    · exact Q1072260.fallback
    · exact Q1063920.fallback
    · exact Q1065900.fallback
    · exact Q1067430.fallback
    · exact Q1067430.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N385
