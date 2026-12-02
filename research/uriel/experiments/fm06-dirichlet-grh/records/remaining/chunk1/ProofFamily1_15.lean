import LowerUnified
import NumericFamily1_15
import RemainingLift1_15
namespace FM06.LowerSum1_307
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 307 = (285751761518858789706861137976362010232391565663574124295150147891112673983954979006110075134884500085527116128995444125970171716152973593/68760860825633610570399085857995301644257658929474678878922478763905130021935819481702265698669754584591621831206388155936640000000000000 : Rat) := by
  rw [ces_terms_cap 307 700 (by decide), primes_eq, entries_eq]
  exact s_0_308
end FM06.LowerSum1_307
namespace FM06.Lower.C1.N307
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 307 = base := by
  unfold coreData; simp only [show 307<NP by decide,ite_true,FM06.LowerSum1_307.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 240581≤q) (hi : q<245553) :
    sumDiv q (wList anchor) 0 ≤ 833744157835 ∨ Ankeny.Checker.checkGen q 307=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=833744157835) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q244860.fallback
    · exact Q242550.fallback
    · exact Q244860.fallback
    · exact Q242970.fallback
    · exact Q242760.fallback
    · exact Q243390.fallback
    · exact Q241500.fallback
    · exact Q243600.fallback
    · exact Q240870.fallback
    · exact Q240870.fallback
    · exact Q241080.fallback
    · exact Q243810.fallback
    · exact Q244860.fallback
    · exact Q243390.fallback
    · exact Q245280.fallback
    · exact Q244020.fallback
    · exact Q242970.fallback
    · exact Q244530.fallback
    · exact Q241230.fallback
    · exact Q244530.fallback
    · exact Q242880.fallback
    · exact Q245520.fallback
    · exact Q241230.fallback
    · exact Q244860.fallback
    · exact Q245310.fallback
    · exact Q244530.fallback
    · exact Q242190.fallback
    · exact Q245310.fallback
    · exact Q242970.fallback
    · exact Q245310.fallback
    · exact Q241230.fallback
    · exact Q243390.fallback
    · exact Q240870.fallback
    · exact Q242970.fallback
    · exact Q243474.fallback
    · exact Q243474.fallback
    · exact Q244860.fallback
    · exact Q242970.fallback
    · exact Q243474.fallback
    · exact Q243390.fallback
    · exact Q240870.fallback
    · exact Q244020.fallback
    · exact Q242970.fallback
    · exact Q244530.fallback
    · exact Q243474.fallback
    · exact Q241230.fallback
    · exact Q245310.fallback
    · exact Q243474.fallback
    · exact Q241230.fallback
    · exact Q240870.fallback
    · exact Q244860.fallback
    · exact Q240870.fallback
    · exact Q244530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N307
namespace FM06.LowerSum1_308
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 308 = (103990367684620877331999818100377763917349891872358542673884334260041160417097815270038400649847457759945993764367628207014292421138343977/25003949391139494752872394857452836961548239610718065046880901368692774553431207084255369344970819848942407938620504783976960000000000000 : Rat) := by
  rw [ces_terms_cap 308 700 (by decide), primes_eq, entries_eq]
  exact s_0_309
end FM06.LowerSum1_308
namespace FM06.Lower.C1.N308
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 308 = base := by
  unfold coreData; simp only [show 308<NP by decide,ite_true,FM06.LowerSum1_308.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 245553≤q) (hi : q<250384) :
    sumDiv q (wList anchor) 0 ≤ 836002431033 ∨ Ankeny.Checker.checkGen q 308=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=836002431033) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q247170.fallback
    · exact Q247170.fallback
    · exact Q249480.fallback
    · exact Q245700.fallback
    · exact Q248430.fallback
    · exact Q246330.fallback
    · exact Q246330.fallback
    · exact Q249900.fallback
    · exact Q247380.fallback
    · exact Q246330.fallback
    · exact Q249690.fallback
    · exact Q247380.fallback
    · exact Q248640.fallback
    · exact Q249690.fallback
    · exact Q246750.fallback
    · exact Q247800.fallback
    · exact Q248850.fallback
    · exact Q247170.fallback
    · exact Q248820.fallback
    · exact Q246840.fallback
    · exact Q248820.fallback
    · exact Q247170.fallback
    · exact Q248820.fallback
    · exact Q246330.fallback
    · exact Q247380.fallback
    · exact Q249690.fallback
    · exact Q246246.fallback
    · exact Q246246.fallback
    · exact Q247170.fallback
    · exact Q246246.fallback
    · exact Q246330.fallback
    · exact Q247380.fallback
    · exact Q249690.fallback
    · exact Q248850.fallback
    · exact Q248820.fallback
    · exact Q246246.fallback
    · exact Q247380.fallback
    · exact Q249690.fallback
    · exact Q246330.fallback
    · exact Q247380.fallback
    · exact Q249690.fallback
    · exact Q248820.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N308
