import LowerUnified
import NumericFamily4_01
import SeedProof4_00
import SeedProof4_01
namespace FM06.LowerSum4_386
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 386 = (168291386340702607705457850888816937085940288270427231881454574897235845046307657066934327565027188625264578259849330251902391413482425396278422874036851165685529470014040979/38398278702368425527464233520808722931793989790495970728115309731663633125756231105012244335647046049426925715360303987801762137750879035705235766504552445585920000000000000 : Rat) := by
  rw [ces_terms_cap 386 700 (by decide), primes_eq, entries_eq]
  exact s_0_387
end FM06.LowerSum4_386
namespace FM06.Lower.C4.N386
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 386 = base := by
  unfold coreData; simp only [show 386<NP by decide,ite_true,FM06.LowerSum4_386.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1080785≤q) (hi : q<1101005) :
    sumDiv q (wList anchor) 0 ≤ 1004609992809 ∨ Ankeny.Checker.checkGen q 386=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1004609992809) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1081080.fallback
    · exact Q1099560.fallback
    · exact Q1097250.fallback
    · exact Q1092630.fallback
    · exact Q1085700.fallback
    · exact Q1090320.fallback
    · exact Q1083390.fallback
    · exact Q1094940.fallback
    · exact Q1088010.fallback
    · exact Q1089270.fallback
    · exact Q1100190.fallback
    · exact Q1097460.fallback
    · exact Q1085280.fallback
    · exact Q1090320.fallback
    · exact Q1094940.fallback
    · exact Q1093950.fallback
    · exact Q1085370.fallback
    · exact Q1092630.fallback
    · exact Q1085700.fallback
    · exact Q1090320.fallback
    · exact Q1083390.fallback
    · exact Q1094940.fallback
    · exact Q1097460.fallback
    · exact Q1092630.fallback
    · exact Q1085700.fallback
    · exact Q1090320.fallback
    · exact Q1083390.fallback
    · exact Q1093950.fallback
    · exact Q1085370.fallback
    · exact Q1089270.fallback
    · exact Q1093950.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N386
namespace FM06.LowerSum4_387
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 387 = (21048821217517833397936341385795895990465767365794532244972565448570183082747728614578952398731093144355643329266193079604948702134240599126847916597166343865407508845193763/4799784837796053190933029190101090366474248723811996341014413716457954140719528888126530541955880756178365714420037998475220267218859879463154470813069055698240000000000000 : Rat) := by
  rw [ces_terms_cap 387 700 (by decide), primes_eq, entries_eq]
  exact s_0_388
end FM06.LowerSum4_387
namespace FM06.Lower.C4.N387
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 387 = base := by
  unfold coreData; simp only [show 387<NP by decide,ite_true,FM06.LowerSum4_387.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1101005≤q) (hi : q<1120511) :
    sumDiv q (wList anchor) 0 ≤ 1006776050734 ∨ Ankeny.Checker.checkGen q 387=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1006776050734) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1111110.fallback
    · exact Q1115730.fallback
    · exact Q1111110.fallback
    · exact Q1101870.fallback
    · exact Q1120350.fallback
    · exact Q1113840.fallback
    · exact Q1108380.fallback
    · exact Q1111110.fallback
    · exact Q1119300.fallback
    · exact Q1106700.fallback
    · exact Q1101240.fallback
    · exact Q1113210.fallback
    · exact Q1120350.fallback
    · exact Q1119690.fallback
    · exact Q1111110.fallback
    · exact Q1111110.fallback
    · exact Q1111110.fallback
    · exact Q1106700.fallback
    · exact Q1113210.fallback
    · exact Q1111110.fallback
    · exact Q1111110.fallback
    · exact Q1101870.fallback
    · exact Q1108380.fallback
    · exact Q1111110.fallback
    · exact Q1119300.fallback
    · exact Q1106700.fallback
    · exact Q1113210.fallback
    · exact Q1119690.fallback
    · exact Q1111110.fallback
    · exact Q1113840.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N387
