import LowerUnified
import NumericFamily2_09
import RemainingLift2_09
namespace FM06.LowerSum2_329
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 329 = (210654555281093398583622219986276288939294504244982777983573651917151309313714865285833392899202556107258406331184361673402163804252346174549887413/49862397447117236699193091520220195608955472547483723885693528359420229775817610995526806519971841102972607766045712083140753918850240000000000000 : Rat) := by
  rw [ces_terms_cap 329 700 (by decide), primes_eq, entries_eq]
  exact s_0_330
end FM06.LowerSum2_329
namespace FM06.Lower.C2.N329
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 329 = base := by
  unfold coreData; simp only [show 329<NP by decide,ite_true,FM06.LowerSum2_329.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 371943≤q) (hi : q<379266) :
    sumDiv q (wList anchor) 0 ≤ 882201761692 ∨ Ankeny.Checker.checkGen q 329=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=882201761692) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q378840.fallback
    · exact Q376530.fallback
    · exact Q374220.fallback
    · exact Q376530.fallback
    · exact Q378840.fallback
    · exact Q376740.fallback
    · exact Q374010.fallback
    · exact Q374010.fallback
    · exact Q376740.fallback
    · exact Q378420.fallback
    · exact Q374850.fallback
    · exact Q378420.fallback
    · exact Q375060.fallback
    · exact Q375060.fallback
    · exact Q379050.fallback
    · exact Q376740.fallback
    · exact Q377580.fallback
    · exact Q377580.fallback
    · exact Q378840.fallback
    · exact Q375060.fallback
    · exact Q378420.fallback
    · exact Q374010.fallback
    · exact Q376530.fallback
    · exact Q373230.fallback
    · exact Q373230.fallback
    · exact Q377520.fallback
    · exact Q375870.fallback
    · exact Q373230.fallback
    · exact Q378510.fallback
    · exact Q378510.fallback
    · exact Q378840.fallback
    · exact Q375870.fallback
    · exact Q376530.fallback
    · exact Q377910.fallback
    · exact Q377910.fallback
    · exact Q376740.fallback
    · exact Q373230.fallback
    · exact Q374010.fallback
    · exact Q377910.fallback
    · exact Q378420.fallback
    · exact Q375870.fallback
    · exact Q375060.fallback
    · exact Q377580.fallback
    · exact Q378510.fallback
    · exact Q372372.fallback
    · exact Q377454.fallback
    · exact Q372372.fallback
    · exact Q378840.fallback
    · exact Q377454.fallback
    · exact Q376530.fallback
    · exact Q376740.fallback
    · exact Q372372.fallback
    · exact Q374010.fallback
    · exact Q378420.fallback
    · exact Q377454.fallback
    · exact Q375060.fallback
    · exact Q377580.fallback
    · exact Q374946.fallback
    · exact Q374946.fallback
    · exact Q373230.fallback
    · exact Q372372.fallback
    · exact Q375870.fallback
    · exact Q374946.fallback
    · exact Q377454.fallback
    · exact Q378510.fallback
    · exact Q377910.fallback
    · exact Q374946.fallback
    · exact Q378840.fallback
    · exact Q376740.fallback
    · exact Q373230.fallback
    · exact Q377910.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N329
namespace FM06.LowerSum2_330
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 330 = (8970320068934544098735443149529861048081308649911199402525241869976820315756345739437049890881233463610763347520434266522805401351650038858612083/2121804146685839859540131554051923217402360533935477612157171419549797011736919616830927937020078344807345011321094131197478890163840000000000000 : Rat) := by
  rw [ces_terms_cap 330 700 (by decide), primes_eq, entries_eq]
  exact s_0_331
end FM06.LowerSum2_330
namespace FM06.Lower.C2.N330
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 330 = base := by
  unfold coreData; simp only [show 330<NP by decide,ite_true,FM06.LowerSum2_330.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 379266≤q) (hi : q<386733) :
    sumDiv q (wList anchor) 0 ≤ 884336219558 ∨ Ankeny.Checker.checkGen q 330=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=884336219558) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q383460.fallback
    · exact Q385770.fallback
    · exact Q381150.fallback
    · exact Q383460.fallback
    · exact Q385770.fallback
    · exact Q384930.fallback
    · exact Q379470.fallback
    · exact Q379470.fallback
    · exact Q382200.fallback
    · exact Q384930.fallback
    · exact Q381990.fallback
    · exact Q381990.fallback
    · exact Q385560.fallback
    · exact Q383040.fallback
    · exact Q381570.fallback
    · exact Q381570.fallback
    · exact Q386400.fallback
    · exact Q384090.fallback
    · exact Q384930.fallback
    · exact Q384090.fallback
    · exact Q381570.fallback
    · exact Q383460.fallback
    · exact Q381990.fallback
    · exact Q379470.fallback
    · exact Q385770.fallback
    · exact Q381810.fallback
    · exact Q381810.fallback
    · exact Q386100.fallback
    · exact Q382470.fallback
    · exact Q382470.fallback
    · exact Q383460.fallback
    · exact Q381810.fallback
    · exact Q385770.fallback
    · exact Q384540.fallback
    · exact Q385710.fallback
    · exact Q384540.fallback
    · exact Q385710.fallback
    · exact Q384930.fallback
    · exact Q381810.fallback
    · exact Q379470.fallback
    · exact Q384540.fallback
    · exact Q381990.fallback
    · exact Q380190.fallback
    · exact Q380190.fallback
    · exact Q382470.fallback
    · exact Q380190.fallback
    · exact Q385710.fallback
    · exact Q381570.fallback
    · exact Q384090.fallback
    · exact Q383460.fallback
    · exact Q385770.fallback
    · exact Q380562.fallback
    · exact Q383838.fallback
    · exact Q383838.fallback
    · exact Q380562.fallback
    · exact Q384930.fallback
    · exact Q379470.fallback
    · exact Q380562.fallback
    · exact Q381990.fallback
    · exact Q383838.fallback
    · exact Q381570.fallback
    · exact Q384090.fallback
    · exact Q381810.fallback
    · exact Q382470.fallback
    · exact Q384540.fallback
    · exact Q380562.fallback
    · exact Q383838.fallback
    · exact Q385710.fallback
    · exact Q380190.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N330
