import LowerUnified
import NumericFamily3_00
import RemainingLift3_00
namespace FM06.LowerSum3_346
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 346 = (28324675422306910338070577905744460227383447555116546574947043652201806642751227345001127141272131817954265734372736667703390401529973797283233182190253/6627064840210230606739445524875236615684271093409220193692288009422593803510108829961906520541803015590297591379354437475184977310964093440000000000000 : Rat) := by
  rw [ces_terms_cap 346 700 (by decide), primes_eq, entries_eq]
  exact s_0_347
end FM06.LowerSum3_346
namespace FM06.Lower.C3.N346
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 346 = base := by
  unfold coreData; simp only [show 346<NP by decide,ite_true,FM06.LowerSum3_346.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 524288≤q) (hi : q<525825) :
    sumDiv q (wList anchor) 0 ≤ 918944368360 ∨ Ankeny.Checker.checkGen q 346=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=918944368360) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q524370.fallback
    · exact Q525210.fallback
    · exact Q525210.fallback
    · exact Q524370.fallback
    · exact Q525030.fallback
    · exact Q525030.fallback
    · exact Q525030.fallback
    · exact Q525210.fallback
    · exact Q525030.fallback
    · exact Q525210.fallback
    · exact Q525210.fallback
    · exact Q525030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N346
namespace FM06.LowerSum3_347
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 347 = (614693317138954398059490556384700713315844435190515453623567243273084163590607301416070690325076882287233396612569463155905804914703258705196657702475901/143724468722059376283661724820731694102652629338312462950701496204352503113625485249798847664250352900614579013039749362743074195431533776480000000000000 : Rat) := by
  rw [ces_terms_cap 347 700 (by decide), primes_eq, entries_eq]
  exact s_0_348
end FM06.LowerSum3_347
namespace FM06.Lower.C3.N347
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 347 = base := by
  unfold coreData; simp only [show 347<NP by decide,ite_true,FM06.LowerSum3_347.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 525825≤q) (hi : q<536185) :
    sumDiv q (wList anchor) 0 ≤ 921019905253 ∨ Ankeny.Checker.checkGen q 347=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=921019905253) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q526680.fallback
    · exact Q531300.fallback
    · exact Q535920.fallback
    · exact Q528990.fallback
    · exact Q526680.fallback
    · exact Q528990.fallback
    · exact Q531300.fallback
    · exact Q533610.fallback
    · exact Q535920.fallback
    · exact Q529620.fallback
    · exact Q526890.fallback
    · exact Q526890.fallback
    · exact Q529620.fallback
    · exact Q532350.fallback
    · exact Q535080.fallback
    · exact Q528360.fallback
    · exact Q531930.fallback
    · exact Q534660.fallback
    · exact Q536130.fallback
    · exact Q526470.fallback
    · exact Q533820.fallback
    · exact Q533820.fallback
    · exact Q532770.fallback
    · exact Q532770.fallback
    · exact Q534660.fallback
    · exact Q529620.fallback
    · exact Q526470.fallback
    · exact Q531930.fallback
    · exact Q526890.fallback
    · exact Q528990.fallback
    · exact Q531960.fallback
    · exact Q527670.fallback
    · exact Q532950.fallback
    · exact Q527340.fallback
    · exact Q531300.fallback
    · exact Q531960.fallback
    · exact Q527670.fallback
    · exact Q527340.fallback
    · exact Q526110.fallback
    · exact Q529230.fallback
    · exact Q531960.fallback
    · exact Q527670.fallback
    · exact Q529230.fallback
    · exact Q526110.fallback
    · exact Q529620.fallback
    · exact Q532950.fallback
    · exact Q528360.fallback
    · exact Q527340.fallback
    · exact Q534660.fallback
    · exact Q526110.fallback
    · exact Q536130.fallback
    · exact Q529230.fallback
    · exact Q526470.fallback
    · exact Q533820.fallback
    · exact Q532770.fallback
    · exact Q534534.fallback
    · exact Q531300.fallback
    · exact Q535920.fallback
    · exact Q534534.fallback
    · exact Q529074.fallback
    · exact Q529074.fallback
    · exact Q534534.fallback
    · exact Q529620.fallback
    · exact Q529074.fallback
    · exact Q528360.fallback
    · exact Q534660.fallback
    · exact Q536130.fallback
    · exact Q533820.fallback
    · exact Q532770.fallback
    · exact Q531960.fallback
    · exact Q527670.fallback
    · exact Q532950.fallback
    · exact Q527340.fallback
    · exact Q529074.fallback
    · exact Q526680.fallback
    · exact Q531300.fallback
    · exact Q535920.fallback
    · exact Q532950.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N347
