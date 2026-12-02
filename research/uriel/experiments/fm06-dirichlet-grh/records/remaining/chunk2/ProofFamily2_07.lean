import LowerUnified
import NumericFamily2_07
import RemainingLift2_07
namespace FM06.LowerSum2_325
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 325 = (4469225197973753370035031448707574834281981352716940380795132870509521284864098759925279456893770393141355114547587823581612825405363355269421799/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 325 700 (by decide), primes_eq, entries_eq]
  exact s_0_326
end FM06.LowerSum2_325
namespace FM06.Lower.C2.N325
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 325 = base := by
  unfold coreData; simp only [show 325<NP by decide,ite_true,FM06.LowerSum2_325.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 344046≤q) (hi : q<350816) :
    sumDiv q (wList anchor) 0 ≤ 873454670083 ∨ Ankeny.Checker.checkGen q 325=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=873454670083) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q344190.fallback
    · exact Q348810.fallback
    · exact Q344190.fallback
    · exact Q346500.fallback
    · exact Q348810.fallback
    · exact Q346710.fallback
    · exact Q346710.fallback
    · exact Q349440.fallback
    · exact Q346290.fallback
    · exact Q346290.fallback
    · exact Q349860.fallback
    · exact Q347130.fallback
    · exact Q347760.fallback
    · exact Q347130.fallback
    · exact Q345030.fallback
    · exact Q345030.fallback
    · exact Q346290.fallback
    · exact Q346710.fallback
    · exact Q344190.fallback
    · exact Q348810.fallback
    · exact Q347490.fallback
    · exact Q347820.fallback
    · exact Q347820.fallback
    · exact Q344190.fallback
    · exact Q348810.fallback
    · exact Q348270.fallback
    · exact Q350610.fallback
    · exact Q350610.fallback
    · exact Q348270.fallback
    · exact Q346710.fallback
    · exact Q347820.fallback
    · exact Q346290.fallback
    · exact Q347130.fallback
    · exact Q348270.fallback
    · exact Q350610.fallback
    · exact Q345030.fallback
    · exact Q348348.fallback
    · exact Q348348.fallback
    · exact Q344190.fallback
    · exact Q348810.fallback
    · exact Q348348.fallback
    · exact Q346710.fallback
    · exact Q346290.fallback
    · exact Q347130.fallback
    · exact Q345030.fallback
    · exact Q348348.fallback
    · exact Q347820.fallback
    · exact Q348270.fallback
    · exact Q350610.fallback
    · exact Q347130.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N325
namespace FM06.LowerSum2_326
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 326 = (8944902538331385469125017181585612708588946853702294964969739435838715364936350226883406780315711696416610553684338435131729526687109961057569733/2121804146685839859540131554051923217402360533935477612157171419549797011736919616830927937020078344807345011321094131197478890163840000000000000 : Rat) := by
  rw [ces_terms_cap 326 700 (by decide), primes_eq, entries_eq]
  exact s_0_327
end FM06.LowerSum2_326
namespace FM06.Lower.C2.N326
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 326 = base := by
  unfold coreData; simp only [show 326<NP by decide,ite_true,FM06.LowerSum2_326.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 350816≤q) (hi : q<357719) :
    sumDiv q (wList anchor) 0 ≤ 875617220487 ∨ Ankeny.Checker.checkGen q 326=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=875617220487) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q353430.fallback
    · exact Q351120.fallback
    · exact Q351120.fallback
    · exact Q353430.fallback
    · exact Q355740.fallback
    · exact Q352170.fallback
    · exact Q357630.fallback
    · exact Q352170.fallback
    · exact Q354900.fallback
    · exact Q357630.fallback
    · exact Q353430.fallback
    · exact Q357000.fallback
    · exact Q355110.fallback
    · exact Q351120.fallback
    · exact Q355110.fallback
    · exact Q357420.fallback
    · exact Q352590.fallback
    · exact Q352590.fallback
    · exact Q357420.fallback
    · exact Q353220.fallback
    · exact Q351540.fallback
    · exact Q357420.fallback
    · exact Q352170.fallback
    · exact Q352590.fallback
    · exact Q355110.fallback
    · exact Q357630.fallback
    · exact Q351780.fallback
    · exact Q356070.fallback
    · exact Q351780.fallback
    · exact Q356070.fallback
    · exact Q353430.fallback
    · exact Q356730.fallback
    · exact Q354090.fallback
    · exact Q354090.fallback
    · exact Q351780.fallback
    · exact Q356730.fallback
    · exact Q356070.fallback
    · exact Q351390.fallback
    · exact Q351780.fallback
    · exact Q352170.fallback
    · exact Q351390.fallback
    · exact Q356070.fallback
    · exact Q357630.fallback
    · exact Q351390.fallback
    · exact Q355110.fallback
    · exact Q357420.fallback
    · exact Q356730.fallback
    · exact Q352590.fallback
    · exact Q354090.fallback
    · exact Q354354.fallback
    · exact Q353430.fallback
    · exact Q351120.fallback
    · exact Q354354.fallback
    · exact Q352716.fallback
    · exact Q352716.fallback
    · exact Q352170.fallback
    · exact Q354354.fallback
    · exact Q357630.fallback
    · exact Q352716.fallback
    · exact Q355110.fallback
    · exact Q357420.fallback
    · exact Q352590.fallback
    · exact Q351780.fallback
    · exact Q354354.fallback
    · exact Q356070.fallback
    · exact Q356730.fallback
    · exact Q354090.fallback
    · exact Q352716.fallback
    · exact Q351390.fallback
    · exact Q354090.fallback
    · exact Q353430.fallback
    · exact Q351120.fallback
    · exact Q352170.fallback
    · exact Q352716.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N326
