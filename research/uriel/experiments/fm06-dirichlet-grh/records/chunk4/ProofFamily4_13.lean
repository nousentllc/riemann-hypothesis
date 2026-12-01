import LowerUnified
import NumericFamily4_13
import SeedProof4_07
import SeedProof4_08
namespace FM06.LowerSum4_410
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 410 = (4321043845081114713308595790716842726676501435339102911221764560938763862407896672080716313663491423803734651264717241061813887483741461021385125101971226379107407615461794471044169363/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 410 700 (by decide), primes_eq, entries_eq]
  exact s_0_411
end FM06.LowerSum4_410
namespace FM06.Lower.C4.N410
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 410 = base := by
  unfold coreData; simp only [show 410<NP by decide,ite_true,FM06.LowerSum4_410.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1653832≤q) (hi : q<1683137) :
    sumDiv q (wList anchor) 0 ≤ 1055446687996 ∨ Ankeny.Checker.checkGen q 410=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1055446687996) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1681680.fallback
    · exact Q1667820.fallback
    · exact Q1674750.fallback
    · exact Q1670760.fallback
    · exact Q1659840.fallback
    · exact Q1662570.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
    · exact Q1677390.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N410
namespace FM06.LowerSum4_411
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 411 = (540426136749510952581139078702005334127116349210450153551198384601429620534007935086485475533837977995154249359194680732060917378689905509997923986293617294003374827514593846599957661/121570879390825390940341039738512830859974786577849597195106535280276465778539520434970316954903768235093912631476250695391852123719017485171753040145769402739300675561280000000000000 : Rat) := by
  rw [ces_terms_cap 411 700 (by decide), primes_eq, entries_eq]
  exact s_0_412
end FM06.LowerSum4_411
namespace FM06.Lower.C4.N411
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 411 = base := by
  unfold coreData; simp only [show 411<NP by decide,ite_true,FM06.LowerSum4_411.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1683137≤q) (hi : q<1712961) :
    sumDiv q (wList anchor) 0 ≤ 1057517304408 ∨ Ankeny.Checker.checkGen q 411=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1057517304408) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1700160.fallback
    · exact Q1709400.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1695330.fallback
    · exact Q1695750.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
    · exact Q1688610.fallback
    · exact Q1711710.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N411
