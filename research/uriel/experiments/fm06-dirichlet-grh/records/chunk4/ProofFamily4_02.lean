import LowerUnified
import NumericFamily4_02
import SeedProof4_01
import SeedProof4_02
namespace FM06.LowerSum4_388
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 388 = (336978483769892875390283996998787887926758145652653773992931233748523388971645257492970220684754814126278434466569206555049068443355678282628716856656852841546334635793917333/76796557404736851054928467041617445863587979580991941456230619463327266251512462210024488671294092098853851430720607975603524275501758071410471533009104891171840000000000000 : Rat) := by
  rw [ces_terms_cap 388 700 (by decide), primes_eq, entries_eq]
  exact s_0_389
end FM06.LowerSum4_388
namespace FM06.Lower.C4.N388
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 388 = base := by
  unfold coreData; simp only [show 388<NP by decide,ite_true,FM06.LowerSum4_388.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1120511≤q) (hi : q<1141476) :
    sumDiv q (wList anchor) 0 ≤ 1008851681745 ∨ Ankeny.Checker.checkGen q 388=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1008851681745) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1141140.fallback
    · exact Q1138830.fallback
    · exact Q1141140.fallback
    · exact Q1138830.fallback
    · exact Q1136520.fallback
    · exact Q1127280.fallback
    · exact Q1141140.fallback
    · exact Q1130220.fallback
    · exact Q1127490.fallback
    · exact Q1132950.fallback
    · exact Q1138830.fallback
    · exact Q1120560.fallback
    · exact Q1132950.fallback
    · exact Q1141140.fallback
    · exact Q1138830.fallback
    · exact Q1127280.fallback
    · exact Q1127490.fallback
    · exact Q1141140.fallback
    · exact Q1138830.fallback
    · exact Q1136520.fallback
    · exact Q1127280.fallback
    · exact Q1130220.fallback
    · exact Q1138830.fallback
    · exact Q1120560.fallback
    · exact Q1138830.fallback
    · exact Q1141140.fallback
    · exact Q1138830.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N388
namespace FM06.LowerSum4_389
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 389 = (16395125303320805862854819476276401632275036187182448119705564016413447024202848029134002249803350876517740206405179592225529343553598569690805247649507975478169047825830008739/3734232603805329382545896709898648305116965507125733153309213871404288321479793474962440761641675228306768525818789562813721367896272986222334178292567725333230720000000000000 : Rat) := by
  rw [ces_terms_cap 389 700 (by decide), primes_eq, entries_eq]
  exact s_0_390
end FM06.LowerSum4_389
namespace FM06.Lower.C4.N389
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 389 = base := by
  unfold coreData; simp only [show 389<NP by decide,ite_true,FM06.LowerSum4_389.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1141476≤q) (hi : q<1161699) :
    sumDiv q (wList anchor) 0 ≤ 1011006563013 ∨ Ankeny.Checker.checkGen q 389=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1011006563013) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1145760.fallback
    · exact Q1148070.fallback
    · exact Q1150380.fallback
    · exact Q1160250.fallback
    · exact Q1154790.fallback
    · exact Q1157520.fallback
    · exact Q1153110.fallback
    · exact Q1149540.fallback
    · exact Q1157100.fallback
    · exact Q1148070.fallback
    · exact Q1150380.fallback
    · exact Q1148070.fallback
    · exact Q1150380.fallback
    · exact Q1154790.fallback
    · exact Q1157520.fallback
    · exact Q1157100.fallback
    · exact Q1154790.fallback
    · exact Q1157520.fallback
    · exact Q1153110.fallback
    · exact Q1149540.fallback
    · exact Q1157100.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N389
