import LowerUnified
import NumericFamily2_04
import RemainingLift2_04
namespace FM06.LowerSum2_319
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 319 = (4449444021636971561208243706015685012512594214765501224352733893915038545950075727078491953870099076179115247938806611565321945759273013553703429/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 319 700 (by decide), primes_eq, entries_eq]
  exact s_0_320
end FM06.LowerSum2_319
namespace FM06.Lower.C2.N319
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 319 = base := by
  unfold coreData; simp only [show 319<NP by decide,ite_true,FM06.LowerSum2_319.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 305478≤q) (hi : q<311794) :
    sumDiv q (wList anchor) 0 ≤ 860240730025 ∨ Ankeny.Checker.checkGen q 319=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=860240730025) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q307230.fallback
    · exact Q309540.fallback
    · exact Q307230.fallback
    · exact Q309540.fallback
    · exact Q311220.fallback
    · exact Q308490.fallback
    · exact Q305760.fallback
    · exact Q308490.fallback
    · exact Q311220.fallback
    · exact Q310590.fallback
    · exact Q307020.fallback
    · exact Q307020.fallback
    · exact Q310590.fallback
    · exact Q307230.fallback
    · exact Q311220.fallback
    · exact Q309120.fallback
    · exact Q310590.fallback
    · exact Q305970.fallback
    · exact Q310800.fallback
    · exact Q309960.fallback
    · exact Q307020.fallback
    · exact Q305970.fallback
    · exact Q309540.fallback
    · exact Q308490.fallback
    · exact Q308880.fallback
    · exact Q308550.fallback
    · exact Q307230.fallback
    · exact Q311190.fallback
    · exact Q311190.fallback
    · exact Q309540.fallback
    · exact Q311610.fallback
    · exact Q311220.fallback
    · exact Q311610.fallback
    · exact Q308490.fallback
    · exact Q310590.fallback
    · exact Q307020.fallback
    · exact Q311610.fallback
    · exact Q311190.fallback
    · exact Q305970.fallback
    · exact Q306306.fallback
    · exact Q306306.fallback
    · exact Q307230.fallback
    · exact Q308154.fallback
    · exact Q308154.fallback
    · exact Q309540.fallback
    · exact Q306306.fallback
    · exact Q311220.fallback
    · exact Q308490.fallback
    · exact Q310590.fallback
    · exact Q307020.fallback
    · exact Q308154.fallback
    · exact Q305970.fallback
    · exact Q306306.fallback
    · exact Q308154.fallback
    · exact Q311190.fallback
    · exact Q311610.fallback
    · exact Q308154.fallback
    · exact Q307230.fallback
    · exact Q311220.fallback
    · exact Q310590.fallback
    · exact Q306306.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N319
namespace FM06.LowerSum2_320
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 320 = (284978713461747982846284464397499313869974390406132669220034291457002696612373429388863682997109446809220974423012086270357089058092784902690635131/67897732693946875505284209729661542956875537085935283589029485425593504375581427738589693984642507033835040362275012198319324485242880000000000000 : Rat) := by
  rw [ces_terms_cap 320 700 (by decide), primes_eq, entries_eq]
  exact s_0_321
end FM06.LowerSum2_320
namespace FM06.Lower.C2.N320
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 320 = base := by
  unfold coreData; simp only [show 320<NP by decide,ite_true,FM06.LowerSum2_320.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 311794≤q) (hi : q<317930) :
    sumDiv q (wList anchor) 0 ≤ 862475689506 ∨ Ankeny.Checker.checkGen q 320=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=862475689506) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q314160.fallback
    · exact Q316470.fallback
    · exact Q311850.fallback
    · exact Q314160.fallback
    · exact Q316470.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q317730.fallback
    · exact Q314160.fallback
    · exact Q317730.fallback
    · exact Q315210.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q312480.fallback
    · exact Q315210.fallback
    · exact Q317730.fallback
    · exact Q316470.fallback
    · exact Q317460.fallback
    · exact Q313170.fallback
    · exact Q313170.fallback
    · exact Q317460.fallback
    · exact Q314160.fallback
    · exact Q317460.fallback
    · exact Q313170.fallback
    · exact Q316470.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q317460.fallback
    · exact Q313170.fallback
    · exact Q317730.fallback
    · exact Q315210.fallback
    · exact Q314160.fallback
    · exact Q316470.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q312018.fallback
    · exact Q312018.fallback
    · exact Q317730.fallback
    · exact Q312018.fallback
    · exact Q315210.fallback
    · exact Q317460.fallback
    · exact Q313170.fallback
    · exact Q312018.fallback
    · exact Q314160.fallback
    · exact Q313950.fallback
    · exact Q316680.fallback
    · exact Q317460.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N320
