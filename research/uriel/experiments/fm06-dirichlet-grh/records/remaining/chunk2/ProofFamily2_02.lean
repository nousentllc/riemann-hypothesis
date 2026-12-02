import LowerUnified
import NumericFamily2_02
import RemainingLift2_02
namespace FM06.LowerSum2_315
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 315 = (27987131109984840533849166933099781198145772188309911663289936733163807760806421177316295508693352848118565801682965749901143476881638324881449/6693388475349652553754358214674836647956973293171853666110950850314817071725298475807343649905609920527902243915123442263340347520000000000000 : Rat) := by
  rw [ces_terms_cap 315 700 (by decide), primes_eq, entries_eq]
  exact s_0_316
end FM06.LowerSum2_315
namespace FM06.Lower.C2.N315
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 315 = base := by
  unfold coreData; simp only [show 315<NP by decide,ite_true,FM06.LowerSum2_315.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 282294≤q) (hi : q<287849) :
    sumDiv q (wList anchor) 0 ≤ 851497192371 ∨ Ankeny.Checker.checkGen q 315=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=851497192371) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q286440.fallback
    · exact Q284130.fallback
    · exact Q284130.fallback
    · exact Q286440.fallback
    · exact Q283920.fallback
    · exact Q286650.fallback
    · exact Q285600.fallback
    · exact Q283290.fallback
    · exact Q283290.fallback
    · exact Q287280.fallback
    · exact Q284970.fallback
    · exact Q286230.fallback
    · exact Q286440.fallback
    · exact Q287490.fallback
    · exact Q284130.fallback
    · exact Q286230.fallback
    · exact Q284970.fallback
    · exact Q283290.fallback
    · exact Q287430.fallback
    · exact Q283140.fallback
    · exact Q287430.fallback
    · exact Q286110.fallback
    · exact Q286440.fallback
    · exact Q284130.fallback
    · exact Q287430.fallback
    · exact Q285090.fallback
    · exact Q285090.fallback
    · exact Q287430.fallback
    · exact Q285090.fallback
    · exact Q283290.fallback
    · exact Q284970.fallback
    · exact Q286230.fallback
    · exact Q286440.fallback
    · exact Q284130.fallback
    · exact Q287742.fallback
    · exact Q287742.fallback
    · exact Q287742.fallback
    · exact Q283290.fallback
    · exact Q284970.fallback
    · exact Q286230.fallback
    · exact Q287430.fallback
    · exact Q287742.fallback
    · exact Q285090.fallback
    · exact Q285090.fallback
    · exact Q285090.fallback
    · exact Q286440.fallback
    · exact Q284130.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N315
namespace FM06.LowerSum2_316
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 316 = (224067266907548622878025704966206664061432879479383547823673820081595730090496407799060760603192726281647026483316163162770558835020119187757567/53547107802797220430034865717398693183655786345374829328887606802518536573802387806458749199244879364223217951320987538106722780160000000000000 : Rat) := by
  rw [ces_terms_cap 316 700 (by decide), primes_eq, entries_eq]
  exact s_0_317
end FM06.LowerSum2_316
namespace FM06.Lower.C2.N316
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 316 = base := by
  unfold coreData; simp only [show 316<NP by decide,ite_true,FM06.LowerSum2_316.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 287849≤q) (hi : q<293800) :
    sumDiv q (wList anchor) 0 ≤ 853641515689 ∨ Ankeny.Checker.checkGen q 316=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=853641515689) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q293370.fallback
    · exact Q288750.fallback
    · exact Q291060.fallback
    · exact Q293370.fallback
    · exact Q289380.fallback
    · exact Q292110.fallback
    · exact Q289380.fallback
    · exact Q292110.fallback
    · exact Q292740.fallback
    · exact Q289170.fallback
    · exact Q292740.fallback
    · exact Q291270.fallback
    · exact Q289800.fallback
    · exact Q292320.fallback
    · exact Q292950.fallback
    · exact Q292740.fallback
    · exact Q288960.fallback
    · exact Q289380.fallback
    · exact Q291270.fallback
    · exact Q292110.fallback
    · exact Q293370.fallback
    · exact Q291720.fallback
    · exact Q291720.fallback
    · exact Q288420.fallback
    · exact Q288420.fallback
    · exact Q293370.fallback
    · exact Q291720.fallback
    · exact Q289380.fallback
    · exact Q292110.fallback
    · exact Q292740.fallback
    · exact Q288420.fallback
    · exact Q291270.fallback
    · exact Q290598.fallback
    · exact Q290598.fallback
    · exact Q293370.fallback
    · exact Q289380.fallback
    · exact Q292110.fallback
    · exact Q290598.fallback
    · exact Q292740.fallback
    · exact Q291270.fallback
    · exact Q291720.fallback
    · exact Q290598.fallback
    · exact Q288420.fallback
    · exact Q290598.fallback
    · exact Q292740.fallback
    · exact Q291720.fallback
    · exact Q288420.fallback
    · exact Q291720.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N316
