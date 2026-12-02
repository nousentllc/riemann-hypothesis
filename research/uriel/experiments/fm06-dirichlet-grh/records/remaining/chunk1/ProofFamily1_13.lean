import LowerUnified
import NumericFamily1_13
import RemainingLift1_13
namespace FM06.LowerSum1_303
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 303 = (927905727795616122842001336124961169945286345637319943706489702892562541547342774861360086312880919117716564564457864342247131526245199/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 303 700 (by decide), primes_eq, entries_eq]
  exact s_0_304
end FM06.LowerSum1_303
namespace FM06.Lower.C1.N303
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 303 = base := by
  unfold coreData; simp only [show 303<NP by decide,ite_true,FM06.LowerSum1_303.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 221684≤q) (hi : q<226264) :
    sumDiv q (wList anchor) 0 ≤ 825045873095 ∨ Ankeny.Checker.checkGen q 303=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=825045873095) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q224070.fallback
    · exact Q221760.fallback
    · exact Q224070.fallback
    · exact Q223860.fallback
    · exact Q224910.fallback
    · exact Q223440.fallback
    · exact Q222180.fallback
    · exact Q225330.fallback
    · exact Q225330.fallback
    · exact Q223860.fallback
    · exact Q225750.fallback
    · exact Q222600.fallback
    · exact Q223020.fallback
    · exact Q225120.fallback
    · exact Q223650.fallback
    · exact Q224280.fallback
    · exact Q224070.fallback
    · exact Q224700.fallback
    · exact Q223080.fallback
    · exact Q224400.fallback
    · exact Q225720.fallback
    · exact Q225060.fallback
    · exact Q224070.fallback
    · exact Q225420.fallback
    · exact Q222300.fallback
    · exact Q224250.fallback
    · exact Q223860.fallback
    · exact Q222870.fallback
    · exact Q222870.fallback
    · exact Q222870.fallback
    · exact Q225330.fallback
    · exact Q224280.fallback
    · exact Q224070.fallback
    · exact Q224700.fallback
    · exact Q222222.fallback
    · exact Q222222.fallback
    · exact Q224070.fallback
    · exact Q222222.fallback
    · exact Q223860.fallback
    · exact Q225330.fallback
    · exact Q223650.fallback
    · exact Q224280.fallback
    · exact Q224070.fallback
    · exact Q222222.fallback
    · exact Q223860.fallback
    · exact Q222870.fallback
    · exact Q225330.fallback
    · exact Q223860.fallback
    · exact Q225330.fallback
    · exact Q224250.fallback
    · exact Q222870.fallback
    · exact Q222870.fallback
    · exact Q222222.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N303
namespace FM06.LowerSum1_304
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 304 = (14858132474803603228555794112025680443587590182209183593741437997637526634874862649409031494648595467941203596290626879119379135177761309/3583627925765921072072916526801058066150236295998680332451985863916879740556915673313473130875296655874481919541701011384320000000000000 : Rat) := by
  rw [ces_terms_cap 304 700 (by decide), primes_eq, entries_eq]
  exact s_0_305
end FM06.LowerSum1_304
namespace FM06.Lower.C1.N304
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 304 = base := by
  unfold coreData; simp only [show 304<NP by decide,ite_true,FM06.LowerSum1_304.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 226264≤q) (hi : q<230939) :
    sumDiv q (wList anchor) 0 ≤ 827272893000 ∨ Ankeny.Checker.checkGen q 304=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=827272893000) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q226380.fallback
    · exact Q228690.fallback
    · exact Q226590.fallback
    · exact Q226590.fallback
    · exact Q229320.fallback
    · exact Q228480.fallback
    · exact Q227430.fallback
    · exact Q227010.fallback
    · exact Q227850.fallback
    · exact Q227010.fallback
    · exact Q230580.fallback
    · exact Q229950.fallback
    · exact Q226590.fallback
    · exact Q228900.fallback
    · exact Q227370.fallback
    · exact Q230010.fallback
    · exact Q227700.fallback
    · exact Q229680.fallback
    · exact Q230010.fallback
    · exact Q227370.fallback
    · exact Q229710.fallback
    · exact Q229710.fallback
    · exact Q227370.fallback
    · exact Q226590.fallback
    · exact Q230010.fallback
    · exact Q229710.fallback
    · exact Q227010.fallback
    · exact Q228900.fallback
    · exact Q228228.fallback
    · exact Q227766.fallback
    · exact Q228228.fallback
    · exact Q227766.fallback
    · exact Q228228.fallback
    · exact Q226590.fallback
    · exact Q227766.fallback
    · exact Q227010.fallback
    · exact Q228228.fallback
    · exact Q227370.fallback
    · exact Q227766.fallback
    · exact Q230010.fallback
    · exact Q229710.fallback
    · exact Q227370.fallback
    · exact Q230010.fallback
    · exact Q229710.fallback
    · exact Q227010.fallback
    · exact Q230010.fallback
    · exact Q229710.fallback
    · exact Q228228.fallback
    · exact Q227766.fallback
    · exact Q228228.fallback
    · exact Q228228.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N304
