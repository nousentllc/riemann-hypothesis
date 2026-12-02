import LowerUnified
import NumericFamily3_04
import RemainingLift3_04
namespace FM06.LowerSum3_354
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 354 = (1217249190671740879601834168104515798402421425123944242058724840110127985958235627653001250463890423996235021989133998596986590853739001338135729566404237937327/283302773970424783680292376203834920293831935625473287970201155646201845217429102501111498171082411620752228650711328035869736186473258666576104960000000000000 : Rat) := by
  rw [ces_terms_cap 354 700 (by decide), primes_eq, entries_eq]
  exact s_0_355
end FM06.LowerSum3_354
namespace FM06.Lower.C3.N354
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 354 = base := by
  unfold coreData; simp only [show 354<NP by decide,ite_true,FM06.LowerSum3_354.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 600405≤q) (hi : q<611634) :
    sumDiv q (wList anchor) 0 ≤ 936208231698 ∨ Ankeny.Checker.checkGen q 354=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=936208231698) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q600600.fallback
    · exact Q602910.fallback
    · exact Q605220.fallback
    · exact Q607530.fallback
    · exact Q600600.fallback
    · exact Q602910.fallback
    · exact Q605220.fallback
    · exact Q607530.fallback
    · exact Q609840.fallback
    · exact Q603330.fallback
    · exact Q606060.fallback
    · exact Q608790.fallback
    · exact Q610470.fallback
    · exact Q602490.fallback
    · exact Q606060.fallback
    · exact Q611310.fallback
    · exact Q605010.fallback
    · exact Q602070.fallback
    · exact Q602070.fallback
    · exact Q605010.fallback
    · exact Q611310.fallback
    · exact Q605220.fallback
    · exact Q602490.fallback
    · exact Q608790.fallback
    · exact Q607530.fallback
    · exact Q604890.fallback
    · exact Q609180.fallback
    · exact Q611490.fallback
    · exact Q602910.fallback
    · exact Q604890.fallback
    · exact Q609180.fallback
    · exact Q611490.fallback
    · exact Q605220.fallback
    · exact Q609960.fallback
    · exact Q607620.fallback
    · exact Q606060.fallback
    · exact Q607620.fallback
    · exact Q604890.fallback
    · exact Q609180.fallback
    · exact Q600780.fallback
    · exact Q609960.fallback
    · exact Q600780.fallback
    · exact Q611490.fallback
    · exact Q600780.fallback
    · exact Q607620.fallback
    · exact Q611310.fallback
    · exact Q605010.fallback
    · exact Q602070.fallback
    · exact Q605682.fallback
    · exact Q605682.fallback
    · exact Q602910.fallback
    · exact Q603330.fallback
    · exact Q606060.fallback
    · exact Q610470.fallback
    · exact Q605682.fallback
    · exact Q604890.fallback
    · exact Q605682.fallback
    · exact Q609960.fallback
    · exact Q607620.fallback
    · exact Q600780.fallback
    · exact Q602910.fallback
    · exact Q603330.fallback
    · exact Q610470.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N354
namespace FM06.LowerSum3_355
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 355 = (304511422051050425295274730225376481795222857305283711909324068049147404222650743991786627806345259860471633509542776841599764252869561306241850901538322105563/70825693492606195920073094050958730073457983906368321992550288911550461304357275625277874542770602905188057162677832008967434046618314666644026240000000000000 : Rat) := by
  rw [ces_terms_cap 355 700 (by decide), primes_eq, entries_eq]
  exact s_0_356
end FM06.LowerSum3_355
namespace FM06.Lower.C3.N355
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 355 = base := by
  unfold coreData; simp only [show 355<NP by decide,ite_true,FM06.LowerSum3_355.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 611634≤q) (hi : q<623073) :
    sumDiv q (wList anchor) 0 ≤ 938345322754 ∨ Ankeny.Checker.checkGen q 355=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=938345322754) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q614460.fallback
    · exact Q612150.fallback
    · exact Q619080.fallback
    · exact Q616770.fallback
    · exact Q621390.fallback
    · exact Q612150.fallback
    · exact Q614460.fallback
    · exact Q616770.fallback
    · exact Q619080.fallback
    · exact Q621390.fallback
    · exact Q622440.fallback
    · exact Q616980.fallback
    · exact Q619710.fallback
    · exact Q621180.fallback
    · exact Q614040.fallback
    · exact Q617610.fallback
    · exact Q618450.fallback
    · exact Q623070.fallback
    · exact Q613410.fallback
    · exact Q615090.fallback
    · exact Q611940.fallback
    · exact Q613830.fallback
    · exact Q612150.fallback
    · exact Q619080.fallback
    · exact Q613830.fallback
    · exact Q616770.fallback
    · exact Q615090.fallback
    · exact Q616980.fallback
    · exact Q613410.fallback
    · exact Q617610.fallback
    · exact Q619710.fallback
    · exact Q621390.fallback
    · exact Q622050.fallback
    · exact Q622710.fallback
    · exact Q622380.fallback
    · exact Q622710.fallback
    · exact Q622380.fallback
    · exact Q612150.fallback
    · exact Q619080.fallback
    · exact Q616770.fallback
    · exact Q616590.fallback
    · exact Q622050.fallback
    · exact Q616590.fallback
    · exact Q616980.fallback
    · exact Q621180.fallback
    · exact Q616590.fallback
    · exact Q622710.fallback
    · exact Q614040.fallback
    · exact Q618450.fallback
    · exact Q622380.fallback
    · exact Q623070.fallback
    · exact Q611940.fallback
    · exact Q612612.fallback
    · exact Q614460.fallback
    · exact Q612150.fallback
    · exact Q619080.fallback
    · exact Q616770.fallback
    · exact Q621180.fallback
    · exact Q614040.fallback
    · exact Q618450.fallback
    · exact Q623070.fallback
    · exact Q611940.fallback
    · exact Q612612.fallback
    · exact Q622050.fallback
    · exact Q622710.fallback
    · exact Q622380.fallback
    · exact Q616590.fallback
    · exact Q614460.fallback
    · exact Q622440.fallback
    · exact Q612612.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N355
