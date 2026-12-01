import LowerUnified
import NumericFamily4_08
import SeedProof4_05
namespace FM06.LowerSum4_400
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 400 = (209603082651697576196737280730657946365575573912062334284374069102259463634362231295538264558593366406786219986542567633945931411556806933357593093307707514184389148017556368878411/47439690998742904475863071802552428068205929802525313979640253022320078836079296305922847435895842100409187352001902605985516257754252016968533401028780382633363066880000000000000 : Rat) := by
  rw [ces_terms_cap 400 700 (by decide), primes_eq, entries_eq]
  exact s_0_401
end FM06.LowerSum4_400
namespace FM06.Lower.C4.N400
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 400 = base := by
  unfold coreData; simp only [show 400<NP by decide,ite_true,FM06.LowerSum4_400.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1387439≤q) (hi : q<1412021) :
    sumDiv q (wList anchor) 0 ≤ 1034399487338 ∨ Ankeny.Checker.checkGen q 400=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1034399487338) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1411410.fallback
    · exact Q1404480.fallback
    · exact Q1406790.fallback
    · exact Q1390620.fallback
    · exact Q1411410.fallback
    · exact Q1409100.fallback
    · exact Q1392300.fallback
    · exact Q1400490.fallback
    · exact Q1408680.fallback
    · exact Q1411410.fallback
    · exact Q1395870.fallback
    · exact Q1411410.fallback
    · exact Q1411410.fallback
    · exact Q1408680.fallback
    · exact Q1411410.fallback
    · exact Q1395870.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N400
namespace FM06.LowerSum4_401
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 401 = (2628062979207580758143498212318283268046089571918147824519428778716762401384503495322166603535243570300991105999024680638226758384670283215180027097646829671193958175746097459468333/594478627827997021713159118525735114229705557837895340807366920685948487914618681833595681931069771320752629004773842031256000604982970587636934181641904169874330931840000000000000 : Rat) := by
  rw [ces_terms_cap 401 700 (by decide), primes_eq, entries_eq]
  exact s_0_402
end FM06.LowerSum4_401
namespace FM06.Lower.C4.N401
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 401 = base := by
  unfold coreData; simp only [show 401<NP by decide,ite_true,FM06.LowerSum4_401.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1412021≤q) (hi : q<1437039) :
    sumDiv q (wList anchor) 0 ≤ 1036539479264 ∨ Ankeny.Checker.checkGen q 401=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1036539479264) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1413720.fallback
    · exact Q1434510.fallback
    · exact Q1432200.fallback
    · exact Q1420650.fallback
    · exact Q1425060.fallback
    · exact Q1414140.fallback
    · exact Q1424430.fallback
    · exact Q1420650.fallback
    · exact Q1425060.fallback
    · exact Q1424430.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N401
