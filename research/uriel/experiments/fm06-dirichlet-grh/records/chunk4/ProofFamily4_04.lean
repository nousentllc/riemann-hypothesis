import LowerUnified
import NumericFamily4_04
import SeedProof4_03
namespace FM06.LowerSum4_392
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 392 = (262782572286088516749478228032091582388412883064588428190172443782732062588513280533176079514614934173075282867282919333504790415829858256211372978057587338354150406561335101199/59747721660885270120734347358378372881871448114011730452947421942468613143676695599399052186266803652908296413100633005019541886340367779557346852681083605331691520000000000000 : Rat) := by
  rw [ces_terms_cap 392 700 (by decide), primes_eq, entries_eq]
  exact s_0_393
end FM06.LowerSum4_392
namespace FM06.Lower.C4.N392
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 392 = base := by
  unfold coreData; simp only [show 392<NP by decide,ite_true,FM06.LowerSum4_392.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1203227≤q) (hi : q<1224546) :
    sumDiv q (wList anchor) 0 ≤ 1017497457585 ∨ Ankeny.Checker.checkGen q 392=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1017497457585) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1217370.fallback
    · exact Q1221990.fallback
    · exact Q1205820.fallback
    · exact Q1217370.fallback
    · exact Q1224300.fallback
    · exact Q1206660.fallback
    · exact Q1212120.fallback
    · exact Q1220940.fallback
    · exact Q1217370.fallback
    · exact Q1222650.fallback
    · exact Q1217370.fallback
    · exact Q1212120.fallback
    · exact Q1217370.fallback
    · exact Q1217370.fallback
    · exact Q1217370.fallback
    · exact Q1224300.fallback
    · exact Q1212120.fallback
    · exact Q1217370.fallback
    · exact Q1217370.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N392
namespace FM06.LowerSum4_393
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 393 = (16433408262124581137233538228052124545470291317655380529322676071520705039236126894756682711839491143338402697796532004501898682026273337997448100520767562932738744901410488989/3734232603805329382545896709898648305116965507125733153309213871404288321479793474962440761641675228306768525818789562813721367896272986222334178292567725333230720000000000000 : Rat) := by
  rw [ces_terms_cap 393 700 (by decide), primes_eq, entries_eq]
  exact s_0_394
end FM06.LowerSum4_393
namespace FM06.Lower.C4.N393
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 393 = base := by
  unfold coreData; simp only [show 393<NP by decide,ite_true,FM06.LowerSum4_393.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1224546≤q) (hi : q<1247459) :
    sumDiv q (wList anchor) 0 ≤ 1019553961502 ∨ Ankeny.Checker.checkGen q 393=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1019553961502) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1231230.fallback
    · exact Q1228920.fallback
    · exact Q1231230.fallback
    · exact Q1226610.fallback
    · exact Q1238160.fallback
    · exact Q1233540.fallback
    · exact Q1244880.fallback
    · exact Q1231230.fallback
    · exact Q1231650.fallback
    · exact Q1242360.fallback
    · exact Q1236900.fallback
    · exact Q1238160.fallback
    · exact Q1233540.fallback
    · exact Q1239810.fallback
    · exact Q1231230.fallback
    · exact Q1238160.fallback
    · exact Q1236900.fallback
    · exact Q1231230.fallback
    · exact Q1231230.fallback
    · exact Q1226610.fallback
    · exact Q1231230.fallback
    · exact Q1231650.fallback
    · exact Q1242360.fallback
    · exact Q1236900.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N393
