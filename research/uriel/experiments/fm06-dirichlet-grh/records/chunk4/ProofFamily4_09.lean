import LowerUnified
import NumericFamily4_09
import SeedProof4_06
namespace FM06.LowerSum4_402
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 402 = (10518208383302081588217423890731761783621595224971081683400313909760408947120636218314017749780082664362221784301497642543645767982409518845366336346922052952980189693568415904184707/2377914511311988086852636474102940456918822231351581363229467682743793951658474727334382727724279085283010516019095368125024002419931882350547736726567616679497323727360000000000000 : Rat) := by
  rw [ces_terms_cap 402 700 (by decide), primes_eq, entries_eq]
  exact s_0_403
end FM06.LowerSum4_402
namespace FM06.Lower.C4.N402
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 402 = base := by
  unfold coreData; simp only [show 402<NP by decide,ite_true,FM06.LowerSum4_402.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1437039≤q) (hi : q<1462501) :
    sumDiv q (wList anchor) 0 ≤ 1038649580687 ∨ Ankeny.Checker.checkGen q 402=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1038649580687) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1441440.fallback
    · exact Q1452990.fallback
    · exact Q1448370.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1452360.fallback
    · exact Q1444170.fallback
    · exact Q1438710.fallback
    · exact Q1455090.fallback
    · exact Q1438710.fallback
    · exact Q1452990.fallback
    · exact Q1458600.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1452990.fallback
    · exact Q1452990.fallback
    · exact Q1452990.fallback
    · exact Q1438710.fallback
    · exact Q1455090.fallback
    · exact Q1452990.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N402
namespace FM06.LowerSum4_403
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 403 = (1315516911143273592079602256696591225833075337320111837135449324561315726322657541261698213012610352166388517542173857587275272025076339601279705632226990006700050744333829423690229/297239313913998510856579559262867557114852778918947670403683460342974243957309340916797840965534885660376314502386921015628000302491485293818467090820952084937165465920000000000000 : Rat) := by
  rw [ces_terms_cap 403 700 (by decide), primes_eq, entries_eq]
  exact s_0_404
end FM06.LowerSum4_403
namespace FM06.Lower.C4.N403
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 403 = base := by
  unfold coreData; simp only [show 403<NP by decide,ite_true,FM06.LowerSum4_403.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1462501≤q) (hi : q<1488416) :
    sumDiv q (wList anchor) 0 ≤ 1040754293746 ∨ Ankeny.Checker.checkGen q 403=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1040754293746) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1471470.fallback
    · exact Q1487640.fallback
    · exact Q1473780.fallback
    · exact Q1469160.fallback
    · exact Q1485120.fallback
    · exact Q1477980.fallback
    · exact Q1468320.fallback
    · exact Q1477980.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N403
