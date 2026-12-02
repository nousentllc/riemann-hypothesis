import LowerUnified
import NumericFamily3_12
import RemainingLift3_12
namespace FM06.LowerSum3_370
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 370 = (3078335845014206540468498153439994169802209882546369197618284954377655922234602920969562020835657299211629895804359522684211343726701893718473521096191356507645981989/709193817199582153960361667397693382815991541274796660088820344337226602545706794294749921152157798587110399246926222451488961683751813732850629579102720000000000000 : Rat) := by
  rw [ces_terms_cap 370 700 (by decide), primes_eq, entries_eq]
  exact s_0_371
end FM06.LowerSum3_370
namespace FM06.Lower.C3.N370
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 370 = base := by
  unfold coreData; simp only [show 370<NP by decide,ite_true,FM06.LowerSum3_370.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 807645≤q) (hi : q<822754) :
    sumDiv q (wList anchor) 0 ≤ 970605030016 ∨ Ankeny.Checker.checkGen q 370=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=970605030016) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q810810.fallback
    · exact Q817740.fallback
    · exact Q820050.fallback
    · exact Q822360.fallback
    · exact Q815430.fallback
    · exact Q816270.fallback
    · exact Q808080.fallback
    · exact Q821730.fallback
    · exact Q813540.fallback
    · exact Q813960.fallback
    · exact Q821100.fallback
    · exact Q809970.fallback
    · exact Q817950.fallback
    · exact Q821940.fallback
    · exact Q817740.fallback
    · exact Q820050.fallback
    · exact Q822360.fallback
    · exact Q821940.fallback
    · exact Q813540.fallback
    · exact Q815100.fallback
    · exact Q813450.fallback
    · exact Q813450.fallback
    · exact Q817740.fallback
    · exact Q820050.fallback
    · exact Q822360.fallback
    · exact Q822120.fallback
    · exact Q816270.fallback
    · exact Q821730.fallback
    · exact Q813960.fallback
    · exact Q813450.fallback
    · exact Q822120.fallback
    · exact Q809970.fallback
    · exact Q817950.fallback
    · exact Q816816.fallback
    · exact Q817740.fallback
    · exact Q820050.fallback
    · exact Q816816.fallback
    · exact Q816270.fallback
    · exact Q808080.fallback
    · exact Q821730.fallback
    · exact Q813960.fallback
    · exact Q821100.fallback
    · exact Q809970.fallback
    · exact Q817950.fallback
    · exact Q816816.fallback
    · exact Q815100.fallback
    · exact Q813450.fallback
    · exact Q822120.fallback
    · exact Q816270.fallback
    · exact Q813960.fallback
    · exact Q815100.fallback
    · exact Q816816.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N370
namespace FM06.LowerSum3_371
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 371 = (192514833893990664266383119632278615993969929611848275638058354604058128543542989588151124994814345818514801212749312402285452308318131102992930891898938967601349829/44324613574973884622522604212355836425999471329674791255551271521076662659106674643421870072009862411694399952932888903218060105234488358303164348693920000000000000 : Rat) := by
  rw [ces_terms_cap 371 700 (by decide), primes_eq, entries_eq]
  exact s_0_372
end FM06.LowerSum3_371
namespace FM06.Lower.C3.N371
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 371 = base := by
  unfold coreData; simp only [show 371<NP by decide,ite_true,FM06.LowerSum3_371.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 822754≤q) (hi : q<838145) :
    sumDiv q (wList anchor) 0 ≤ 972668009773 ∨ Ankeny.Checker.checkGen q 371=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=972668009773) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q824670.fallback
    · exact Q833910.fallback
    · exact Q826980.fallback
    · exact Q836220.fallback
    · exact Q829290.fallback
    · exact Q835380.fallback
    · exact Q829920.fallback
    · exact Q832650.fallback
    · exact Q827190.fallback
    · exact Q824460.fallback
    · exact Q838110.fallback
    · exact Q828240.fallback
    · exact Q825930.fallback
    · exact Q830760.fallback
    · exact Q830760.fallback
    · exact Q832650.fallback
    · exact Q827190.fallback
    · exact Q824460.fallback
    · exact Q826980.fallback
    · exact Q836220.fallback
    · exact Q830280.fallback
    · exact Q830280.fallback
    · exact Q832650.fallback
    · exact Q827190.fallback
    · exact Q828240.fallback
    · exact Q830280.fallback
    · exact Q825930.fallback
    · exact Q830760.fallback
    · exact Q828828.fallback
    · exact Q828828.fallback
    · exact Q829920.fallback
    · exact Q828828.fallback
    · exact Q832650.fallback
    · exact Q828240.fallback
    · exact Q825930.fallback
    · exact Q830760.fallback
    · exact Q828828.fallback
    · exact Q830280.fallback
    · exact Q833910.fallback
    · exact Q835380.fallback
    · exact Q829920.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N371
