import LowerUnified
import NumericFamily4_12
import SeedProof4_07
namespace FM06.LowerSum4_408
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 408 = (42213336065865689930105921893804112621917675714984011705034321330349700257578516464265828975078122519005428400880400388779655572631701768313414604828289884844270591316873337298554203/9511658045247952347410545896411761827675288925406325452917870730975175806633898909337530910897116341132042064076381472500096009679727529402190946906270466717989294909440000000000000 : Rat) := by
  rw [ces_terms_cap 408 700 (by decide), primes_eq, entries_eq]
  exact s_0_409
end FM06.LowerSum4_408
namespace FM06.Lower.C4.N408
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 408 = base := by
  unfold coreData; simp only [show 408<NP by decide,ite_true,FM06.LowerSum4_408.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1596745≤q) (hi : q<1625038) :
    sumDiv q (wList anchor) 0 ≤ 1051264506750 ∨ Ankeny.Checker.checkGen q 408=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1051264506750) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1621620.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1607760.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1624350.fallback
    · exact Q1607970.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1610070.fallback
    · exact Q1623930.fallback
    · exact Q1610070.fallback
    · exact Q1607970.fallback
    · exact Q1607970.fallback
    · exact Q1623930.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N408
namespace FM06.LowerSum4_409
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 409 = (1079666757539194408818009326170915340626389132502508730027815801589416732798690208155148614699757760312344280039141826053588686672087768166664198359830679687154631914309710818236893697/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 409 700 (by decide), primes_eq, entries_eq]
  exact s_0_410
end FM06.LowerSum4_409
namespace FM06.Lower.C4.N409
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 409 = base := by
  unfold coreData; simp only [show 409<NP by decide,ite_true,FM06.LowerSum4_409.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1625038≤q) (hi : q<1653832) :
    sumDiv q (wList anchor) 0 ≤ 1053337349218 ∨ Ankeny.Checker.checkGen q 409=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1053337349218) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1651650.fallback
    · exact Q1649340.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1632540.fallback
    · exact Q1627920.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
    · exact Q1647030.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N409
