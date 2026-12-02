import LowerUnified
import NumericFamily1_00
import RemainingLift1_00
namespace FM06.LowerSum1_277
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 277 = (2291451176672799158819188087086712132580229071814036603038302780575070963660913632732200101839395932637421105131787650830535523/565449250038038784279163738153996489388168099906406465662153827729873560486066585946865358661332491790560401223040000000000000 : Rat) := by
  rw [ces_terms_cap 277 700 (by decide), primes_eq, entries_eq]
  exact s_0_278
end FM06.LowerSum1_277
namespace FM06.Lower.C1.N277
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 277 = base := by
  unfold coreData; simp only [show 277<NP by decide,ite_true,FM06.LowerSum1_277.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 131072≤q) (hi : q<131968) :
    sumDiv q (wList anchor) 0 ≤ 766781112327 ∨ Ankeny.Checker.checkGen q 277=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=766781112327) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q131670.fallback
    · exact Q131670.fallback
    · exact Q131880.fallback
    · exact Q131670.fallback
    · exact Q131340.fallback
    · exact Q131580.fallback
    · exact Q131100.fallback
    · exact Q131580.fallback
    · exact Q131880.fallback
    · exact Q131340.fallback
    · exact Q131670.fallback
    · exact Q131376.fallback
    · exact Q131670.fallback
    · exact Q131376.fallback
    · exact Q131880.fallback
    · exact Q131274.fallback
    · exact Q131274.fallback
    · exact Q131670.fallback
    · exact Q131274.fallback
    · exact Q131376.fallback
    · exact Q131580.fallback
    · exact Q131100.fallback
    · exact Q131670.fallback
    · exact Q131670.fallback
    · exact Q131670.fallback
    · exact Q131100.fallback
    · exact Q131670.fallback
    · exact Q131376.fallback
    · exact Q131274.fallback
    · exact Q131670.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N277
namespace FM06.LowerSum1_278
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 278 = (9174011594004317943863701172227603311616665492309935376533429214327089000252873797197196382927007080688367565603894698435346467/2261797000152155137116654952615985957552672399625625862648615310919494241944266343787461434645329967162241604892160000000000000 : Rat) := by
  rw [ces_terms_cap 278 700 (by decide), primes_eq, entries_eq]
  exact s_0_279
end FM06.LowerSum1_278
namespace FM06.Lower.C1.N278
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 278 = base := by
  unfold coreData; simp only [show 278<NP by decide,ite_true,FM06.LowerSum1_278.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 131968≤q) (hi : q<134823) :
    sumDiv q (wList anchor) 0 ≤ 769069808468 ∨ Ankeny.Checker.checkGen q 278=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=769069808468) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q133980.fallback
    · exact Q133770.fallback
    · exact Q132090.fallback
    · exact Q133980.fallback
    · exact Q132090.fallback
    · exact Q133560.fallback
    · exact Q134190.fallback
    · exact Q132720.fallback
    · exact Q134820.fallback
    · exact Q133350.fallback
    · exact Q132930.fallback
    · exact Q132990.fallback
    · exact Q134640.fallback
    · exact Q133980.fallback
    · exact Q132990.fallback
    · exact Q134310.fallback
    · exact Q132660.fallback
    · exact Q133320.fallback
    · exact Q132600.fallback
    · exact Q133380.fallback
    · exact Q134550.fallback
    · exact Q132990.fallback
    · exact Q134160.fallback
    · exact Q132210.fallback
    · exact Q133110.fallback
    · exact Q132090.fallback
    · exact Q132240.fallback
    · exact Q133950.fallback
    · exact Q132720.fallback
    · exact Q133320.fallback
    · exact Q134820.fallback
    · exact Q132210.fallback
    · exact Q133350.fallback
    · exact Q132930.fallback
    · exact Q132132.fallback
    · exact Q133518.fallback
    · exact Q133980.fallback
    · exact Q132594.fallback
    · exact Q134316.fallback
    · exact Q132090.fallback
    · exact Q133560.fallback
    · exact Q134190.fallback
    · exact Q132720.fallback
    · exact Q134820.fallback
    · exact Q133350.fallback
    · exact Q132990.fallback
    · exact Q132990.fallback
    · exact Q134310.fallback
    · exact Q132594.fallback
    · exact Q132660.fallback
    · exact Q133320.fallback
    · exact Q133380.fallback
    · exact Q132990.fallback
    · exact Q134316.fallback
    · exact Q134160.fallback
    · exact Q133110.fallback
    · exact Q132090.fallback
    · exact Q132240.fallback
    · exact Q133950.fallback
    · exact Q133980.fallback
    · exact Q132090.fallback
    · exact Q133980.fallback
    · exact Q132990.fallback
    · exact Q133980.fallback
    · exact Q132990.fallback
    · exact Q134310.fallback
    · exact Q133380.fallback
    · exact Q134550.fallback
    · exact Q132990.fallback
    · exact Q133110.fallback
    · exact Q132240.fallback
    · exact Q133518.fallback
    · exact Q133980.fallback
    · exact Q132990.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N278
