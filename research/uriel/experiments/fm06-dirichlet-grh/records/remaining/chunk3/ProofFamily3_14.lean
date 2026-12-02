import LowerUnified
import NumericFamily3_14
import RemainingLift3_14
namespace FM06.LowerSum3_374
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 374 = (1151044775841446541246118811711868185161740034118933122532606819779599704787115173149624585855560978656588108463144014680829299548420385448690861067130127966459758417347/264529293815444143427214901939339631790364844895499154213129988437785522749548634271941720589754858872992178919103480974405382708039426522353284833005314560000000000000 : Rat) := by
  rw [ces_terms_cap 374 700 (by decide), primes_eq, entries_eq]
  exact s_0_375
end FM06.LowerSum3_374
namespace FM06.Lower.C3.N374
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 374 = base := by
  unfold coreData; simp only [show 374<NP by decide,ite_true,FM06.LowerSum3_374.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 869797≤q) (hi : q<886069) :
    sumDiv q (wList anchor) 0 ≤ 978997465058 ∨ Ankeny.Checker.checkGen q 374=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=978997465058) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q870870.fallback
    · exact Q877800.fallback
    · exact Q870870.fallback
    · exact Q880110.fallback
    · exact Q882420.fallback
    · exact Q881790.fallback
    · exact Q881790.fallback
    · exact Q879060.fallback
    · exact Q870870.fallback
    · exact Q876330.fallback
    · exact Q881790.fallback
    · exact Q885360.fallback
    · exact Q878220.fallback
    · exact Q871080.fallback
    · exact Q885780.fallback
    · exact Q873810.fallback
    · exact Q883890.fallback
    · exact Q878220.fallback
    · exact Q873810.fallback
    · exact Q876330.fallback
    · exact Q880110.fallback
    · exact Q875160.fallback
    · exact Q870870.fallback
    · exact Q879450.fallback
    · exact Q879450.fallback
    · exact Q881790.fallback
    · exact Q879450.fallback
    · exact Q885360.fallback
    · exact Q878220.fallback
    · exact Q871080.fallback
    · exact Q885780.fallback
    · exact Q873810.fallback
    · exact Q883890.fallback
    · exact Q870870.fallback
    · exact Q877800.fallback
    · exact Q881790.fallback
    · exact Q879060.fallback
    · exact Q870870.fallback
    · exact Q881790.fallback
    · exact Q885360.fallback
    · exact Q878220.fallback
    · exact Q885780.fallback
    · exact Q875160.fallback
    · exact Q870870.fallback
    · exact Q879450.fallback
    · exact Q881790.fallback
    · exact Q870870.fallback
    · exact Q877800.fallback
    · exact Q881790.fallback
    · exact Q881790.fallback
    · exact Q879060.fallback
    · exact Q881790.fallback
    · exact Q875160.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N374
namespace FM06.LowerSum3_375
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 375 = (143968766616707339226605586585817076943099186788847868351720102871379706242794663469812025654487615376050789877201469906871293104042428023790409700576277375593539587409/33066161726930517928401862742417453973795605611937394276641248554723190343693579283992715073719357359124022364887935121800672838504928315294160604125664320000000000000 : Rat) := by
  rw [ces_terms_cap 375 700 (by decide), primes_eq, entries_eq]
  exact s_0_376
end FM06.LowerSum3_375
namespace FM06.Lower.C3.N375
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 375 = base := by
  unfold coreData; simp only [show 375<NP by decide,ite_true,FM06.LowerSum3_375.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 886069≤q) (hi : q<901765) :
    sumDiv q (wList anchor) 0 ≤ 981245361357 ∨ Ankeny.Checker.checkGen q 375=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=981245361357) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q900900.fallback
    · exact Q893970.fallback
    · exact Q896280.fallback
    · exact Q891660.fallback
    · exact Q895440.fallback
    · exact Q898170.fallback
    · exact Q892710.fallback
    · exact Q889980.fallback
    · exact Q888930.fallback
    · exact Q898380.fallback
    · exact Q893550.fallback
    · exact Q901320.fallback
    · exact Q893970.fallback
    · exact Q888930.fallback
    · exact Q896280.fallback
    · exact Q892710.fallback
    · exact Q889980.fallback
    · exact Q896610.fallback
    · exact Q888030.fallback
    · exact Q893970.fallback
    · exact Q896280.fallback
    · exact Q895440.fallback
    · exact Q898170.fallback
    · exact Q898380.fallback
    · exact Q893550.fallback
    · exact Q901320.fallback
    · exact Q893970.fallback
    · exact Q895440.fallback
    · exact Q898170.fallback
    · exact Q898380.fallback
    · exact Q893550.fallback
    · exact Q901320.fallback
    · exact Q896610.fallback
    · exact Q888030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N375
