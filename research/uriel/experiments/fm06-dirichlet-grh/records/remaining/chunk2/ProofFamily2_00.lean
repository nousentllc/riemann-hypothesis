import LowerUnified
import NumericFamily2_00
import RemainingLift2_00
namespace FM06.LowerSum2_311
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 311 = (89141993356626587080796275647850452727948801687398974103286838265304678753904862470262722202454562311926552918872720325345894572239820714923/21384627716772052887394115701836538811364131927066625131344890895574495436822039858809404632286293675807994389505186716496295040000000000000 : Rat) := by
  rw [ces_terms_cap 311 700 (by decide), primes_eq, entries_eq]
  exact s_0_312
end FM06.LowerSum2_311
namespace FM06.Lower.C2.N311
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 311 = base := by
  unfold coreData; simp only [show 311<NP by decide,ite_true,FM06.LowerSum2_311.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 262144≤q) (hi : q<265746) :
    sumDiv q (wList anchor) 0 ≤ 842682861442 ∨ Ankeny.Checker.checkGen q 311=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=842682861442) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q264810.fallback
    · exact Q264180.fallback
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q264180.fallback
    · exact Q264810.fallback
    · exact Q263670.fallback
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q263670.fallback
    · exact Q265200.fallback
    · exact Q264810.fallback
    · exact Q264180.fallback
    · exact Q263670.fallback
    · exact Q264810.fallback
    · exact Q264264.fallback
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q264810.fallback
    · exact Q264180.fallback
    · exact Q263670.fallback
    · exact Q263670.fallback
    · exact Q264180.fallback
    · exact Q263670.fallback
    · exact Q263340.fallback
    · exact Q265650.fallback
    · exact Q264180.fallback
    · exact Q263340.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N311
namespace FM06.LowerSum2_312
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 312 = (1427367401700125744517849096406789005594435769782751255826575663443375849983961073472670052872657288797558452624744241699668374951429480546643/342154043468352846198305851229384620981826110833066002101518254329191926989152637740950474116580698812927910232082987463940720640000000000000 : Rat) := by
  rw [ces_terms_cap 312 700 (by decide), primes_eq, entries_eq]
  exact s_0_313
end FM06.LowerSum2_312
namespace FM06.Lower.C2.N312
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 312 = base := by
  unfold coreData; simp only [show 312<NP by decide,ite_true,FM06.LowerSum2_312.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 265746≤q) (hi : q<271240) :
    sumDiv q (wList anchor) 0 ≤ 844845115987 ∨ Ankeny.Checker.checkGen q 312=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=844845115987) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q270270.fallback
    · exact Q267960.fallback
    · exact Q267960.fallback
    · exact Q270270.fallback
    · exact Q267540.fallback
    · exact Q270270.fallback
    · exact Q267750.fallback
    · exact Q267330.fallback
    · exact Q270480.fallback
    · exact Q267960.fallback
    · exact Q266910.fallback
    · exact Q266910.fallback
    · exact Q270900.fallback
    · exact Q266490.fallback
    · exact Q267120.fallback
    · exact Q269010.fallback
    · exact Q267330.fallback
    · exact Q265980.fallback
    · exact Q265980.fallback
    · exact Q270270.fallback
    · exact Q269280.fallback
    · exact Q269610.fallback
    · exact Q267960.fallback
    · exact Q265980.fallback
    · exact Q269610.fallback
    · exact Q266760.fallback
    · exact Q265980.fallback
    · exact Q269610.fallback
    · exact Q267330.fallback
    · exact Q266910.fallback
    · exact Q270270.fallback
    · exact Q267960.fallback
    · exact Q269178.fallback
    · exact Q269178.fallback
    · exact Q269178.fallback
    · exact Q267330.fallback
    · exact Q266910.fallback
    · exact Q265980.fallback
    · exact Q269610.fallback
    · exact Q269178.fallback
    · exact Q269610.fallback
    · exact Q266910.fallback
    · exact Q270270.fallback
    · exact Q267960.fallback
    · exact Q265980.fallback
    · exact Q270270.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N312
