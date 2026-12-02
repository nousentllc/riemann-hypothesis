import LowerUnified
import NumericFamily3_06
import RemainingLift3_06
namespace FM06.LowerSum3_358
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 358 = (1220408482560272630000035142885873292439928145285985191560321023246372443846396618172795301529020798110271745759057726118119836507341588822216671288313879525577/283302773970424783680292376203834920293831935625473287970201155646201845217429102501111498171082411620752228650711328035869736186473258666576104960000000000000 : Rat) := by
  rw [ces_terms_cap 358 700 (by decide), primes_eq, entries_eq]
  exact s_0_359
end FM06.LowerSum3_358
namespace FM06.Lower.C3.N358
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 358 = base := by
  unfold coreData; simp only [show 358<NP by decide,ite_true,FM06.LowerSum3_358.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 647230≤q) (hi : q<658694) :
    sumDiv q (wList anchor) 0 ≤ 944852412010 ∨ Ankeny.Checker.checkGen q 358=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=944852412010) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q658350.fallback
    · exact Q651420.fallback
    · exact Q656040.fallback
    · exact Q649110.fallback
    · exact Q653730.fallback
    · exact Q649110.fallback
    · exact Q651420.fallback
    · exact Q653730.fallback
    · exact Q656040.fallback
    · exact Q658350.fallback
    · exact Q649740.fallback
    · exact Q652470.fallback
    · exact Q657930.fallback
    · exact Q656880.fallback
    · exact Q653310.fallback
    · exact Q654360.fallback
    · exact Q650370.fallback
    · exact Q651630.fallback
    · exact Q657510.fallback
    · exact Q654360.fallback
    · exact Q651420.fallback
    · exact Q653310.fallback
    · exact Q656040.fallback
    · exact Q657510.fallback
    · exact Q651630.fallback
    · exact Q650370.fallback
    · exact Q652470.fallback
    · exact Q657930.fallback
    · exact Q656370.fallback
    · exact Q652080.fallback
    · exact Q647790.fallback
    · exact Q650760.fallback
    · exact Q652740.fallback
    · exact Q650760.fallback
    · exact Q652740.fallback
    · exact Q651420.fallback
    · exact Q656040.fallback
    · exact Q647790.fallback
    · exact Q652080.fallback
    · exact Q656880.fallback
    · exact Q650760.fallback
    · exact Q653310.fallback
    · exact Q654360.fallback
    · exact Q652740.fallback
    · exact Q651420.fallback
    · exact Q656040.fallback
    · exact Q649740.fallback
    · exact Q656880.fallback
    · exact Q653310.fallback
    · exact Q654360.fallback
    · exact Q656370.fallback
    · exact Q652080.fallback
    · exact Q650760.fallback
    · exact Q652740.fallback
    · exact Q658350.fallback
    · exact Q649740.fallback
    · exact Q656880.fallback
    · exact Q656370.fallback
    · exact Q652080.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N358
namespace FM06.LowerSum3_359
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 359 = (109601560642818233520063350641044662552063387223002326950261627388251335465989658396258821692045626157669951695284993390506328386619864844879237083723421507560567/25426423963845624335306240764294184096371416222386227595325553719246615608264261949474756960854646442962512521401341691219308822735974965325205420160000000000000 : Rat) := by
  rw [ces_terms_cap 359 700 (by decide), primes_eq, entries_eq]
  exact s_0_360
end FM06.LowerSum3_359
namespace FM06.Lower.C3.N359
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 359 = base := by
  unfold coreData; simp only [show 359<NP by decide,ite_true,FM06.LowerSum3_359.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 658694≤q) (hi : q<671670) :
    sumDiv q (wList anchor) 0 ≤ 946964395877 ∨ Ankeny.Checker.checkGen q 359=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=946964395877) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q660660.fallback
    · exact Q667590.fallback
    · exact Q669900.fallback
    · exact Q662970.fallback
    · exact Q671580.fallback
    · exact Q666120.fallback
    · exact Q664020.fallback
    · exact Q660450.fallback
    · exact Q671160.fallback
    · exact Q662340.fallback
    · exact Q666330.fallback
    · exact Q661710.fallback
    · exact Q671370.fallback
    · exact Q663810.fallback
    · exact Q668220.fallback
    · exact Q666120.fallback
    · exact Q662340.fallback
    · exact Q663810.fallback
    · exact Q661710.fallback
    · exact Q671370.fallback
    · exact Q666330.fallback
    · exact Q664950.fallback
    · exact Q661980.fallback
    · exact Q664620.fallback
    · exact Q660330.fallback
    · exact Q664950.fallback
    · exact Q662970.fallback
    · exact Q664620.fallback
    · exact Q661980.fallback
    · exact Q664950.fallback
    · exact Q671580.fallback
    · exact Q666120.fallback
    · exact Q668610.fallback
    · exact Q668610.fallback
    · exact Q664020.fallback
    · exact Q660450.fallback
    · exact Q671160.fallback
    · exact Q661980.fallback
    · exact Q668610.fallback
    · exact Q664620.fallback
    · exact Q662340.fallback
    · exact Q660330.fallback
    · exact Q668220.fallback
    · exact Q666666.fallback
    · exact Q669900.fallback
    · exact Q666666.fallback
    · exact Q662970.fallback
    · exact Q666666.fallback
    · exact Q671580.fallback
    · exact Q666120.fallback
    · exact Q664020.fallback
    · exact Q660450.fallback
    · exact Q671160.fallback
    · exact Q668220.fallback
    · exact Q664950.fallback
    · exact Q666666.fallback
    · exact Q660330.fallback
    · exact Q668610.fallback
    · exact Q667590.fallback
    · exact Q669900.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N359
