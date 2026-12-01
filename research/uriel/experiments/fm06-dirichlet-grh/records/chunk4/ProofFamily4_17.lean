import LowerUnified
import NumericFamily4_17
import SeedProof4_09
namespace FM06.LowerSum4_418
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 418 = (4339648960948174328944048820144042304588778301934104028239851719286489123004500659433631885712568868104829966541910048154843334092634644506244218882320310032120841164039536863800287663/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 418 700 (by decide), primes_eq, entries_eq]
  exact s_0_419
end FM06.LowerSum4_418
namespace FM06.Lower.C4.N418
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 418 = base := by
  unfold coreData; simp only [show 418<NP by decide,ite_true,FM06.LowerSum4_418.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1901486≤q) (hi : q<1933293) :
    sumDiv q (wList anchor) 0 ≤ 1072315402637 ∨ Ankeny.Checker.checkGen q 418=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1072315402637) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1921920.fallback
    · exact Q1924230.fallback
    · exact Q1931160.fallback
    · exact Q1912680.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
    · exact Q1902810.fallback
    · exact Q1919190.fallback
    · exact Q1919190.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N418
namespace FM06.LowerSum4_419
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 419 = (227408303353183981141109177924812212998837787240422924384959354655794982768057716331816085397635196844544361361127055192549639515439961462714419533491887555084446364637146905445133949209/50938198464755838804002895650436876130329435576118981224749638282435839161208059062252562804104678890504349392588549041369186039838268326286964523821077379747766983060176320000000000000 : Rat) := by
  rw [ces_terms_cap 419 700 (by decide), primes_eq, entries_eq]
  exact s_0_420
end FM06.LowerSum4_419
namespace FM06.Lower.C4.N419
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 419 = base := by
  unfold coreData; simp only [show 419<NP by decide,ite_true,FM06.LowerSum4_419.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1933293≤q) (hi : q<1967550) :
    sumDiv q (wList anchor) 0 ≤ 1074378628706 ∨ Ankeny.Checker.checkGen q 419=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1074378628706) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1951950.fallback
    · exact Q1963500.fallback
    · exact Q1965810.fallback
    · exact Q1965810.fallback
    · exact Q1949220.fallback
    · exact Q1946490.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1967070.fallback
    · exact Q1967070.fallback
    · exact Q1946490.fallback
    · exact Q1965810.fallback
    · exact Q1965810.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1946490.fallback
    · exact Q1939938.fallback
    · exact Q1939938.fallback
    · exact Q1939938.fallback
    · exact Q1965810.fallback
    · exact Q1939938.fallback
    · exact Q1946490.fallback
    · exact Q1967070.fallback
    · exact Q1939938.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N419
