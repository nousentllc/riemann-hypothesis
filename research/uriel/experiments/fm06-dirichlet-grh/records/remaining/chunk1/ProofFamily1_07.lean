import LowerUnified
import NumericFamily1_07
import RemainingLift1_07
namespace FM06.LowerSum1_291
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 291 = (1567943546591667132060580593136007078217315366380745136813996546884428733600033044552879890635263738765067255921026188024076845464809/382212876041587145058971472568372234017729980375285871635237400161783248779534521471146878293013721829616245684908384320000000000000 : Rat) := by
  rw [ces_terms_cap 291 700 (by decide), primes_eq, entries_eq]
  exact s_0_292
end FM06.LowerSum1_291
namespace FM06.Lower.C1.N291
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 291 = base := by
  unfold coreData; simp only [show 291<NP by decide,ite_true,FM06.LowerSum1_291.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 173285≤q) (hi : q<177036) :
    sumDiv q (wList anchor) 0 ≤ 798226149886 ∨ Ankeny.Checker.checkGen q 291=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=798226149886) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q175560.fallback
    · exact Q174720.fallback
    · exact Q174930.fallback
    · exact Q175560.fallback
    · exact Q173880.fallback
    · exact Q176610.fallback
    · exact Q175770.fallback
    · exact Q173460.fallback
    · exact Q174300.fallback
    · exact Q175140.fallback
    · exact Q175350.fallback
    · exact Q174510.fallback
    · exact Q177030.fallback
    · exact Q175890.fallback
    · exact Q173910.fallback
    · exact Q175560.fallback
    · exact Q174570.fallback
    · exact Q173910.fallback
    · exact Q175890.fallback
    · exact Q174900.fallback
    · exact Q175230.fallback
    · exact Q176880.fallback
    · exact Q175890.fallback
    · exact Q174420.fallback
    · exact Q175950.fallback
    · exact Q173910.fallback
    · exact Q175140.fallback
    · exact Q175350.fallback
    · exact Q174174.fallback
    · exact Q175560.fallback
    · exact Q174174.fallback
    · exact Q176358.fallback
    · exact Q176358.fallback
    · exact Q175812.fallback
    · exact Q174174.fallback
    · exact Q176358.fallback
    · exact Q174300.fallback
    · exact Q174174.fallback
    · exact Q175890.fallback
    · exact Q173910.fallback
    · exact Q175890.fallback
    · exact Q174900.fallback
    · exact Q175230.fallback
    · exact Q176880.fallback
    · exact Q176358.fallback
    · exact Q175890.fallback
    · exact Q173910.fallback
    · exact Q175560.fallback
    · exact Q175890.fallback
    · exact Q173910.fallback
    · exact Q174570.fallback
    · exact Q173910.fallback
    · exact Q174420.fallback
    · exact Q175950.fallback
    · exact Q174174.fallback
    · exact Q175560.fallback
    · exact Q176358.fallback
    · exact Q176358.fallback
    · exact Q175812.fallback
    · exact Q176358.fallback
    · exact Q175560.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N291
namespace FM06.LowerSum1_292
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 292 = (25108222065369795379332934603989295346490400465514303369171094270129271334655608031260067320962548451408316671247270398757369762164319/6115406016665394320943543561093955744283679686004573946163798402588531980472552343538350052688219549273859930958534149120000000000000 : Rat) := by
  rw [ces_terms_cap 292 700 (by decide), primes_eq, entries_eq]
  exact s_0_293
end FM06.LowerSum1_292
namespace FM06.Lower.C1.N292
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 292 = base := by
  unfold coreData; simp only [show 292<NP by decide,ite_true,FM06.LowerSum1_292.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 177036≤q) (hi : q<180692) :
    sumDiv q (wList anchor) 0 ≤ 800507124089 ∨ Ankeny.Checker.checkGen q 292=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=800507124089) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q180180.fallback
    · exact Q177870.fallback
    · exact Q180180.fallback
    · exact Q177450.fallback
    · exact Q180180.fallback
    · exact Q178500.fallback
    · exact Q179550.fallback
    · exact Q178710.fallback
    · exact Q178710.fallback
    · exact Q180600.fallback
    · exact Q177660.fallback
    · exact Q178080.fallback
    · exact Q179340.fallback
    · exact Q178920.fallback
    · exact Q179760.fallback
    · exact Q177240.fallback
    · exact Q178290.fallback
    · exact Q180180.fallback
    · exact Q179520.fallback
    · exact Q179010.fallback
    · exact Q177840.fallback
    · exact Q179400.fallback
    · exact Q177480.fallback
    · exact Q178710.fallback
    · exact Q178920.fallback
    · exact Q179760.fallback
    · exact Q180180.fallback
    · exact Q180642.fallback
    · exact Q180642.fallback
    · exact Q180642.fallback
    · exact Q178710.fallback
    · exact Q179340.fallback
    · exact Q178920.fallback
    · exact Q179760.fallback
    · exact Q180642.fallback
    · exact Q178710.fallback
    · exact Q180180.fallback
    · exact Q178710.fallback
    · exact Q178710.fallback
    · exact Q179010.fallback
    · exact Q179400.fallback
    · exact Q180642.fallback
    · exact Q180180.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N292
