import LowerUnified
import NumericFamily4_06
import SeedProof4_04
namespace FM06.LowerSum4_396
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 396 = (131692903536006779124130754225034514746079819113272903436718629624237206493403340593314411690656210416301732327087954344735002678420345565665707073361897768913843476823417348537/29873860830442635060367173679189186440935724057005865226473710971234306571838347799699526093133401826454148206550316502509770943170183889778673426340541802665845760000000000000 : Rat) := by
  rw [ces_terms_cap 396 700 (by decide), primes_eq, entries_eq]
  exact s_0_397
end FM06.LowerSum4_396
namespace FM06.Lower.C4.N396
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 396 = base := by
  unfold coreData; simp only [show 396<NP by decide,ite_true,FM06.LowerSum4_396.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1292054≤q) (hi : q<1314946) :
    sumDiv q (wList anchor) 0 ≤ 1025979118518 ∨ Ankeny.Checker.checkGen q 396=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1025979118518) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1295910.fallback
    · exact Q1302840.fallback
    · exact Q1312080.fallback
    · exact Q1299480.fallback
    · exact Q1296750.fallback
    · exact Q1313130.fallback
    · exact Q1302210.fallback
    · exact Q1313760.fallback
    · exact Q1312740.fallback
    · exact Q1304160.fallback
    · exact Q1302840.fallback
    · exact Q1312080.fallback
    · exact Q1302210.fallback
    · exact Q1302840.fallback
    · exact Q1304160.fallback
    · exact Q1299480.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N396
namespace FM06.LowerSum4_397
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 397 = (6538955151038127293215036270977449657784659898863156777482158989830443268424687855945625736332336547698583580176459294162761449430301000056270965673664702004124893888260770945883/1482490343710715764870720993829763377131435306328916061863757906947502463627478009560088982371745065637787104750059456437047383054820375530266668782149386957292595840000000000000 : Rat) := by
  rw [ces_terms_cap 397 700 (by decide), primes_eq, entries_eq]
  exact s_0_398
end FM06.LowerSum4_397
namespace FM06.Lower.C4.N397
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 397 = base := by
  unfold coreData; simp only [show 397<NP by decide,ite_true,FM06.LowerSum4_397.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1314946≤q) (hi : q<1339550) :
    sumDiv q (wList anchor) 0 ≤ 1028013470532 ∨ Ankeny.Checker.checkGen q 397=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1028013470532) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1321320.fallback
    · exact Q1335180.fallback
    · exact Q1316700.fallback
    · exact Q1328250.fallback
    · exact Q1325940.fallback
    · exact Q1318590.fallback
    · exact Q1328040.fallback
    · exact Q1328040.fallback
    · exact Q1325940.fallback
    · exact Q1328040.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N397
