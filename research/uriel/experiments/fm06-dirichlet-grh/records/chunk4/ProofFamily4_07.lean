import LowerUnified
import NumericFamily4_07
import SeedProof4_04
import SeedProof4_05
namespace FM06.LowerSum4_398
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 398 = (26170750161040176794880920630784989473536732440864742579147437526645277221302278220485946873133307534195990326605999246196169961447635111261805897525079119995242981901167526773907/5929961374842863059482883975319053508525741225315664247455031627790009854509912038240355929486980262551148419000237825748189532219281502121066675128597547829170383360000000000000 : Rat) := by
  rw [ces_terms_cap 398 700 (by decide), primes_eq, entries_eq]
  exact s_0_399
end FM06.LowerSum4_398
namespace FM06.Lower.C4.N398
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 398 = base := by
  unfold coreData; simp only [show 398<NP by decide,ite_true,FM06.LowerSum4_398.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1339550≤q) (hi : q<1363284) :
    sumDiv q (wList anchor) 0 ≤ 1030169489406 ∨ Ankeny.Checker.checkGen q 398=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1030169489406) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1351350.fallback
    · exact Q1360590.fallback
    · exact Q1339800.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1362900.fallback
    · exact Q1349040.fallback
    · exact Q1345890.fallback
    · exact Q1348620.fallback
    · exact Q1345890.fallback
    · exact Q1354080.fallback
    · exact Q1343160.fallback
    · exact Q1356600.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1349040.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1349040.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1346730.fallback
    · exact Q1345890.fallback
    · exact Q1354080.fallback
    · exact Q1343160.fallback
    · exact Q1345890.fallback
    · exact Q1360590.fallback
    · exact Q1345890.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N398
namespace FM06.LowerSum4_399
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 399 = (3273200610382028379417210283143064399866290445969186131065066351929478934178636951210889737380439335675018037173608408784989382085526178093683960194293055367688935494602521005629/741245171855357882435360496914881688565717653164458030931878953473751231813739004780044491185872532818893552375029728218523691527410187765133334391074693478646297920000000000000 : Rat) := by
  rw [ces_terms_cap 399 700 (by decide), primes_eq, entries_eq]
  exact s_0_400
end FM06.LowerSum4_399
namespace FM06.Lower.C4.N399
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 399 = base := by
  unfold coreData; simp only [show 399<NP by decide,ite_true,FM06.LowerSum4_399.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1363284≤q) (hi : q<1387439) :
    sumDiv q (wList anchor) 0 ≤ 1032287189133 ∨ Ankeny.Checker.checkGen q 399=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1032287189133) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1381380.fallback
    · exact Q1374450.fallback
    · exact Q1381380.fallback
    · exact Q1367520.fallback
    · exact Q1381380.fallback
    · exact Q1376550.fallback
    · exact Q1385670.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1385670.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1376550.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1385670.fallback
    · exact Q1381380.fallback
    · exact Q1374450.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N399
