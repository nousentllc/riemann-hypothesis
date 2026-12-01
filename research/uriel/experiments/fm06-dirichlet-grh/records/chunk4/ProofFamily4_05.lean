import LowerUnified
import NumericFamily4_05
import SeedProof4_03
import SeedProof4_04
namespace FM06.LowerSum4_394
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 394 = (65771430182951798106632938684900772834756683660860026450643639792267397232700714377826788460891108136280610052991295755001269024211363618160564152760532128684832167835085628081/14936930415221317530183586839594593220467862028502932613236855485617153285919173899849763046566700913227074103275158251254885471585091944889336713170270901332922880000000000000 : Rat) := by
  rw [ces_terms_cap 394 700 (by decide), primes_eq, entries_eq]
  exact s_0_395
end FM06.LowerSum4_394
namespace FM06.Lower.C4.N394
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 394 = base := by
  unfold coreData; simp only [show 394<NP by decide,ite_true,FM06.LowerSum4_394.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1247459≤q) (hi : q<1269560) :
    sumDiv q (wList anchor) 0 ≤ 1021722944542 ∨ Ankeny.Checker.checkGen q 394=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1021722944542) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1261260.fallback
    · exact Q1256640.fallback
    · exact Q1268190.fallback
    · exact Q1253070.fallback
    · exact Q1255800.fallback
    · exact Q1266720.fallback
    · exact Q1269450.fallback
    · exact Q1256640.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N394
namespace FM06.LowerSum4_395
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 395 = (1028266186554832886087643733750153054126145916669439978283700212495101293421240959302610921051048779037229101298298763602215793628688799200100321928665059670624305429945814329/233389537737833086409118544368665519069810344195358322081825866962768020092487092185152547602604701769173032863674347675857585493517061638895886143285482833326920000000000000 : Rat) := by
  rw [ces_terms_cap 395 700 (by decide), primes_eq, entries_eq]
  exact s_0_396
end FM06.LowerSum4_395
namespace FM06.Lower.C4.N395
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 395 = base := by
  unfold coreData; simp only [show 395<NP by decide,ite_true,FM06.LowerSum4_395.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1269560≤q) (hi : q<1292054) :
    sumDiv q (wList anchor) 0 ≤ 1023853755619 ∨ Ankeny.Checker.checkGen q 395=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1023853755619) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1291290.fallback
    · exact Q1272810.fallback
    · exact Q1275120.fallback
    · exact Q1272810.fallback
    · exact Q1288980.fallback
    · exact Q1282050.fallback
    · exact Q1291290.fallback
    · exact Q1277430.fallback
    · exact Q1291290.fallback
    · exact Q1283100.fallback
    · exact Q1288770.fallback
    · exact Q1284780.fallback
    · exact Q1272810.fallback
    · exact Q1277430.fallback
    · exact Q1282710.fallback
    · exact Q1291290.fallback
    · exact Q1272810.fallback
    · exact Q1283100.fallback
    · exact Q1291290.fallback
    · exact Q1272810.fallback
    · exact Q1282050.fallback
    · exact Q1291290.fallback
    · exact Q1283100.fallback
    · exact Q1284780.fallback
    · exact Q1272810.fallback
    · exact Q1282710.fallback
    · exact Q1272810.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N395
