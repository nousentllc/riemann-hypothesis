import LowerUnified
import NumericFamily4_11
import SeedProof4_07
namespace FM06.LowerSum4_406
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 406 = (363508304386049418045552700028599943714599601559795969213349406690306982880032645899792317714951877723535489243780186048740029883522897551434625632649164877281276170246777192752033/81997052114206485753539188762170360583407663150054529766533368370475653505464645770151128542216520182172776414451564418104275945514892494846473680226469540672321507840000000000000 : Rat) := by
  rw [ces_terms_cap 406 700 (by decide), primes_eq, entries_eq]
  exact s_0_407
end FM06.LowerSum4_406
namespace FM06.Lower.C4.N406
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 406 = base := by
  unfold coreData; simp only [show 406<NP by decide,ite_true,FM06.LowerSum4_406.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1541629≤q) (hi : q<1568944) :
    sumDiv q (wList anchor) 0 ≤ 1047069625259 ∨ Ankeny.Checker.checkGen q 406=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1047069625259) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1561560.fallback
    · exact Q1556100.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
    · exact Q1560090.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N406
namespace FM06.LowerSum4_407
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 407 = (82402747375610855161040593551373956011318514201602876760514019215173370726183517469472409630622426916226394994299646327869605922307203778971126112285941679967995104641494885134319/18577457119624906928536222453929222319678298682434229400230216271435890247331833807299865060345930353773519656399182563476750018905717830863654193176309505308572841620000000000000 : Rat) := by
  rw [ces_terms_cap 407 700 (by decide), primes_eq, entries_eq]
  exact s_0_408
end FM06.LowerSum4_407
namespace FM06.Lower.C4.N407
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 407 = base := by
  unfold coreData; simp only [show 407<NP by decide,ite_true,FM06.LowerSum4_407.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1568944≤q) (hi : q<1596745) :
    sumDiv q (wList anchor) 0 ≤ 1049186365943 ∨ Ankeny.Checker.checkGen q 407=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1049186365943) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1591590.fallback
    · exact Q1570800.fallback
    · exact Q1580040.fallback
    · exact Q1593900.fallback
    · exact Q1575420.fallback
    · exact Q1589280.fallback
    · exact Q1591590.fallback
    · exact Q1577940.fallback
    · exact Q1569750.fallback
    · exact Q1583400.fallback
    · exact Q1591590.fallback
    · exact Q1591590.fallback
    · exact Q1591590.fallback
    · exact Q1583400.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N407
