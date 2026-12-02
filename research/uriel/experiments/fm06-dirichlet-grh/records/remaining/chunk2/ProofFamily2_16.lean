import LowerUnified
import NumericFamily2_16
import RemainingLift2_16
namespace FM06.LowerSum2_343
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 343 = (3533553776167256851688824021532324604787958646915655497738877819802937515021336799384171584517835308404337003997278905473037055324973512241455960070141/828383105026278825842430690609404576960533886676152524211536001177824225438763603745238315067725376948787198922419304684398122163870511680000000000000 : Rat) := by
  rw [ces_terms_cap 343 700 (by decide), primes_eq, entries_eq]
  exact s_0_344
end FM06.LowerSum2_343
namespace FM06.Lower.C2.N343
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 343 = base := by
  unfold coreData; simp only [show 343<NP by decide,ite_true,FM06.LowerSum2_343.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 487256≤q) (hi : q<496367) :
    sumDiv q (wList anchor) 0 ≤ 912546148902 ∨ Ankeny.Checker.checkGen q 343=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=912546148902) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q489720.fallback
    · exact Q492030.fallback
    · exact Q494340.fallback
    · exact Q487410.fallback
    · exact Q487410.fallback
    · exact Q489720.fallback
    · exact Q492030.fallback
    · exact Q494340.fallback
    · exact Q488670.fallback
    · exact Q494130.fallback
    · exact Q488670.fallback
    · exact Q491400.fallback
    · exact Q494130.fallback
    · exact Q492660.fallback
    · exact Q489090.fallback
    · exact Q496230.fallback
    · exact Q494760.fallback
    · exact Q490770.fallback
    · exact Q487830.fallback
    · exact Q490770.fallback
    · exact Q489720.fallback
    · exact Q492030.fallback
    · exact Q487830.fallback
    · exact Q494340.fallback
    · exact Q489090.fallback
    · exact Q496230.fallback
    · exact Q488670.fallback
    · exact Q494130.fallback
    · exact Q487410.fallback
    · exact Q489060.fallback
    · exact Q493350.fallback
    · exact Q488070.fallback
    · exact Q495330.fallback
    · exact Q493350.fallback
    · exact Q488070.fallback
    · exact Q489720.fallback
    · exact Q492030.fallback
    · exact Q495330.fallback
    · exact Q494340.fallback
    · exact Q487410.fallback
    · exact Q490620.fallback
    · exact Q489060.fallback
    · exact Q493350.fallback
    · exact Q495690.fallback
    · exact Q490620.fallback
    · exact Q495690.fallback
    · exact Q488670.fallback
    · exact Q494130.fallback
    · exact Q492660.fallback
    · exact Q488070.fallback
    · exact Q490620.fallback
    · exact Q489090.fallback
    · exact Q496230.fallback
    · exact Q494760.fallback
    · exact Q490770.fallback
    · exact Q495330.fallback
    · exact Q487830.fallback
    · exact Q495690.fallback
    · exact Q492492.fallback
    · exact Q492492.fallback
    · exact Q489720.fallback
    · exact Q492030.fallback
    · exact Q494340.fallback
    · exact Q492492.fallback
    · exact Q492660.fallback
    · exact Q494760.fallback
    · exact Q490770.fallback
    · exact Q489060.fallback
    · exact Q493350.fallback
    · exact Q492492.fallback
    · exact Q488070.fallback
    · exact Q490620.fallback
    · exact Q495690.fallback
    · exact Q492660.fallback
    · exact Q489060.fallback
    · exact Q493350.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N343
namespace FM06.LowerSum2_344
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 344 = (113149150464046885965273977463399149882755774838540474753963715421474210003213259753452417235325727835407664426472998140548063715321029337368639495747137/26508259360840922426957782099500946462737084373636880774769152037690375214040435319847626082167212062361190365517417749900739909243856373760000000000000 : Rat) := by
  rw [ces_terms_cap 344 700 (by decide), primes_eq, entries_eq]
  exact s_0_345
end FM06.LowerSum2_344
namespace FM06.Lower.C2.N344
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 344 = base := by
  unfold coreData; simp only [show 344<NP by decide,ite_true,FM06.LowerSum2_344.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 496367≤q) (hi : q<506636) :
    sumDiv q (wList anchor) 0 ≤ 914560177272 ∨ Ankeny.Checker.checkGen q 344=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=914560177272) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q501270.fallback
    · exact Q496650.fallback
    · exact Q505890.fallback
    · exact Q503580.fallback
    · exact Q496650.fallback
    · exact Q498960.fallback
    · exact Q501270.fallback
    · exact Q503580.fallback
    · exact Q505890.fallback
    · exact Q502320.fallback
    · exact Q505050.fallback
    · exact Q499590.fallback
    · exact Q496860.fallback
    · exact Q499590.fallback
    · exact Q502320.fallback
    · exact Q505050.fallback
    · exact Q503370.fallback
    · exact Q497490.fallback
    · exact Q499380.fallback
    · exact Q505470.fallback
    · exact Q501270.fallback
    · exact Q499380.fallback
    · exact Q503370.fallback
    · exact Q499590.fallback
    · exact Q505890.fallback
    · exact Q505470.fallback
    · exact Q497490.fallback
    · exact Q503580.fallback
    · exact Q497640.fallback
    · exact Q506220.fallback
    · exact Q499290.fallback
    · exact Q497640.fallback
    · exact Q501270.fallback
    · exact Q500610.fallback
    · exact Q500610.fallback
    · exact Q496650.fallback
    · exact Q506220.fallback
    · exact Q505890.fallback
    · exact Q499290.fallback
    · exact Q503580.fallback
    · exact Q503880.fallback
    · exact Q496470.fallback
    · exact Q502320.fallback
    · exact Q497640.fallback
    · exact Q505050.fallback
    · exact Q506220.fallback
    · exact Q499590.fallback
    · exact Q496470.fallback
    · exact Q503880.fallback
    · exact Q504390.fallback
    · exact Q504390.fallback
    · exact Q503370.fallback
    · exact Q499290.fallback
    · exact Q496470.fallback
    · exact Q504390.fallback
    · exact Q497490.fallback
    · exact Q499380.fallback
    · exact Q505470.fallback
    · exact Q500610.fallback
    · exact Q498498.fallback
    · exact Q501270.fallback
    · exact Q496650.fallback
    · exact Q505890.fallback
    · exact Q498498.fallback
    · exact Q503580.fallback
    · exact Q502320.fallback
    · exact Q505050.fallback
    · exact Q499590.fallback
    · exact Q498498.fallback
    · exact Q503370.fallback
    · exact Q499380.fallback
    · exact Q497640.fallback
    · exact Q506220.fallback
    · exact Q500610.fallback
    · exact Q503880.fallback
    · exact Q504390.fallback
    · exact Q501270.fallback
    · exact Q502320.fallback
    · exact Q503880.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N344
