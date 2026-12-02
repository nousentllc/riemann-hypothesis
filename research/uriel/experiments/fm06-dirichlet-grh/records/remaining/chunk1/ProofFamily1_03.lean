import LowerUnified
import NumericFamily1_03
import RemainingLift1_03
namespace FM06.LowerSum1_283
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 283 = (183191106264543665361889793402315116217429175888460107533066550419769374581686478409558912443952823699754983073251158877287456614529/44966220710774958242231937949220262825615291808857161368851458842562735150533473114252573916825143744660734786459809920000000000000 : Rat) := by
  rw [ces_terms_cap 283 700 (by decide), primes_eq, entries_eq]
  exact s_0_284
end FM06.LowerSum1_283
namespace FM06.Lower.C1.N283
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 283 = base := by
  unfold coreData; simp only [show 283<NP by decide,ite_true,FM06.LowerSum1_283.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 146727≤q) (hi : q<149900) :
    sumDiv q (wList anchor) 0 ≤ 780205430185 ∨ Ankeny.Checker.checkGen q 283=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=780205430185) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q147840.fallback
    · exact Q147420.fallback
    · exact Q147630.fallback
    · exact Q149730.fallback
    · exact Q149730.fallback
    · exact Q147630.fallback
    · exact Q148050.fallback
    · exact Q148680.fallback
    · exact Q149100.fallback
    · exact Q149310.fallback
    · exact Q149520.fallback
    · exact Q148470.fallback
    · exact Q146790.fallback
    · exact Q148830.fallback
    · exact Q146850.fallback
    · exact Q149160.fallback
    · exact Q148200.fallback
    · exact Q147030.fallback
    · exact Q147900.fallback
    · exact Q148770.fallback
    · exact Q147630.fallback
    · exact Q149730.fallback
    · exact Q148470.fallback
    · exact Q149160.fallback
    · exact Q149226.fallback
    · exact Q149226.fallback
    · exact Q148764.fallback
    · exact Q147378.fallback
    · exact Q148512.fallback
    · exact Q149226.fallback
    · exact Q147630.fallback
    · exact Q149730.fallback
    · exact Q148050.fallback
    · exact Q148680.fallback
    · exact Q149100.fallback
    · exact Q149310.fallback
    · exact Q149520.fallback
    · exact Q148470.fallback
    · exact Q149226.fallback
    · exact Q148830.fallback
    · exact Q146850.fallback
    · exact Q147900.fallback
    · exact Q148770.fallback
    · exact Q147630.fallback
    · exact Q149730.fallback
    · exact Q147630.fallback
    · exact Q149730.fallback
    · exact Q147630.fallback
    · exact Q148200.fallback
    · exact Q147030.fallback
    · exact Q147900.fallback
    · exact Q148770.fallback
    · exact Q149226.fallback
    · exact Q149226.fallback
    · exact Q148764.fallback
    · exact Q147378.fallback
    · exact Q148512.fallback
    · exact Q149226.fallback
    · exact Q149226.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N283
namespace FM06.LowerSum1_284
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 284 = (733414979670070922420150299615705594985348276955971382164549014013853640844831061536769264492983930547998678495459487983140009445741/179864882843099832968927751796881051302461167235428645475405835370250940602133892457010295667300574978642939145839239680000000000000 : Rat) := by
  rw [ces_terms_cap 284 700 (by decide), primes_eq, entries_eq]
  exact s_0_285
end FM06.LowerSum1_284
namespace FM06.Lower.C1.N284
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 284 = base := by
  unfold coreData; simp only [show 284<NP by decide,ite_true,FM06.LowerSum1_284.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 149900≤q) (hi : q<152993) :
    sumDiv q (wList anchor) 0 ≤ 782546344794 ∨ Ankeny.Checker.checkGen q 284=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=782546344794) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q150150.fallback
    · exact Q150150.fallback
    · exact Q152460.fallback
    · exact Q150150.fallback
    · exact Q152880.fallback
    · exact Q149940.fallback
    · exact Q151620.fallback
    · exact Q152250.fallback
    · exact Q151410.fallback
    · exact Q150360.fallback
    · exact Q152040.fallback
    · exact Q150570.fallback
    · exact Q151830.fallback
    · exact Q150150.fallback
    · exact Q151470.fallback
    · exact Q150480.fallback
    · exact Q151800.fallback
    · exact Q152490.fallback
    · exact Q152490.fallback
    · exact Q150930.fallback
    · exact Q152490.fallback
    · exact Q150960.fallback
    · exact Q151410.fallback
    · exact Q150360.fallback
    · exact Q152040.fallback
    · exact Q150150.fallback
    · exact Q151536.fallback
    · exact Q150696.fallback
    · exact Q152334.fallback
    · exact Q151536.fallback
    · exact Q151410.fallback
    · exact Q151536.fallback
    · exact Q152490.fallback
    · exact Q150930.fallback
    · exact Q150960.fallback
    · exact Q150150.fallback
    · exact Q151470.fallback
    · exact Q151800.fallback
    · exact Q152490.fallback
    · exact Q152490.fallback
    · exact Q152490.fallback
    · exact Q150696.fallback
    · exact Q150150.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N284
