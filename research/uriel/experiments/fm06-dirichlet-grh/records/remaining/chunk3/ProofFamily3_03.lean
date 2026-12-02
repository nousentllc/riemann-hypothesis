import LowerUnified
import NumericFamily3_03
import RemainingLift3_03
namespace FM06.LowerSum3_352
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 352 = (55100554943780880024875198694519571039705856373702668489016604842477004204495990706751404269061460003721655902012341985160688065817343076884901461931473775569/12840918933503672914687473142383452477907396515602188689867474476881670038183755354158028245714783529552508947341023367064917220916634953725829120000000000000 : Rat) := by
  rw [ces_terms_cap 352 700 (by decide), primes_eq, entries_eq]
  exact s_0_353
end FM06.LowerSum3_352
namespace FM06.Lower.C3.N352
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 352 = base := by
  unfold coreData; simp only [show 352<NP by decide,ite_true,FM06.LowerSum3_352.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 577997≤q) (hi : q<588807) :
    sumDiv q (wList anchor) 0 ≤ 931925214574 ∨ Ankeny.Checker.checkGen q 352=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=931925214574) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q584430.fallback
    · exact Q586740.fallback
    · exact Q579810.fallback
    · exact Q579810.fallback
    · exact Q582120.fallback
    · exact Q584430.fallback
    · exact Q586740.fallback
    · exact Q586950.fallback
    · exact Q578760.fallback
    · exact Q581490.fallback
    · exact Q584220.fallback
    · exact Q578760.fallback
    · exact Q581490.fallback
    · exact Q584220.fallback
    · exact Q586950.fallback
    · exact Q585480.fallback
    · exact Q581910.fallback
    · exact Q578550.fallback
    · exact Q582540.fallback
    · exact Q579390.fallback
    · exact Q585480.fallback
    · exact Q586950.fallback
    · exact Q582330.fallback
    · exact Q578760.fallback
    · exact Q582330.fallback
    · exact Q581490.fallback
    · exact Q582540.fallback
    · exact Q579390.fallback
    · exact Q584220.fallback
    · exact Q586740.fallback
    · exact Q581910.fallback
    · exact Q579810.fallback
    · exact Q583440.fallback
    · exact Q587730.fallback
    · exact Q583440.fallback
    · exact Q583110.fallback
    · exact Q584430.fallback
    · exact Q583110.fallback
    · exact Q586740.fallback
    · exact Q587730.fallback
    · exact Q583440.fallback
    · exact Q586950.fallback
    · exact Q578760.fallback
    · exact Q581490.fallback
    · exact Q584220.fallback
    · exact Q587730.fallback
    · exact Q585480.fallback
    · exact Q578550.fallback
    · exact Q583110.fallback
    · exact Q582540.fallback
    · exact Q582330.fallback
    · exact Q581196.fallback
    · exact Q584430.fallback
    · exact Q581196.fallback
    · exact Q586950.fallback
    · exact Q578760.fallback
    · exact Q581490.fallback
    · exact Q581196.fallback
    · exact Q585480.fallback
    · exact Q578550.fallback
    · exact Q582540.fallback
    · exact Q583440.fallback
    · exact Q581196.fallback
    · exact Q583110.fallback
    · exact Q584430.fallback
    · exact Q583440.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N352
namespace FM06.LowerSum3_353
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 353 = (152056022550673136982580904425624143455983679750088403847853048926409808803918827163593439746255011043719786113582198261896190186038397978943579409642274458119/35412846746303097960036547025479365036728991953184160996275144455775230652178637812638937271385301452594028581338916004483717023309157333322013120000000000000 : Rat) := by
  rw [ces_terms_cap 353 700 (by decide), primes_eq, entries_eq]
  exact s_0_354
end FM06.LowerSum3_353
namespace FM06.Lower.C3.N353
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 353 = base := by
  unfold coreData; simp only [show 353<NP by decide,ite_true,FM06.LowerSum3_353.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 588807≤q) (hi : q<600405) :
    sumDiv q (wList anchor) 0 ≤ 933982763870 ∨ Ankeny.Checker.checkGen q 353=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=933982763870) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q589050.fallback
    · exact Q598290.fallback
    · exact Q595980.fallback
    · exact Q593670.fallback
    · exact Q589050.fallback
    · exact Q591360.fallback
    · exact Q593670.fallback
    · exact Q595980.fallback
    · exact Q598290.fallback
    · exact Q592410.fallback
    · exact Q597870.fallback
    · exact Q595140.fallback
    · exact Q592620.fallback
    · exact Q596190.fallback
    · exact Q590520.fallback
    · exact Q594510.fallback
    · exact Q598920.fallback
    · exact Q594090.fallback
    · exact Q589260.fallback
    · exact Q590730.fallback
    · exact Q594090.fallback
    · exact Q595980.fallback
    · exact Q589260.fallback
    · exact Q597870.fallback
    · exact Q592620.fallback
    · exact Q590730.fallback
    · exact Q595140.fallback
    · exact Q594510.fallback
    · exact Q596190.fallback
    · exact Q593670.fallback
    · exact Q592020.fallback
    · exact Q596310.fallback
    · exact Q594660.fallback
    · exact Q600270.fallback
    · exact Q589380.fallback
    · exact Q593340.fallback
    · exact Q593340.fallback
    · exact Q598290.fallback
    · exact Q595980.fallback
    · exact Q589380.fallback
    · exact Q594660.fallback
    · exact Q600270.fallback
    · exact Q596310.fallback
    · exact Q592020.fallback
    · exact Q592410.fallback
    · exact Q597870.fallback
    · exact Q595140.fallback
    · exact Q596310.fallback
    · exact Q594660.fallback
    · exact Q592620.fallback
    · exact Q600270.fallback
    · exact Q590520.fallback
    · exact Q589380.fallback
    · exact Q598920.fallback
    · exact Q594090.fallback
    · exact Q589260.fallback
    · exact Q593340.fallback
    · exact Q596904.fallback
    · exact Q596904.fallback
    · exact Q598290.fallback
    · exact Q595980.fallback
    · exact Q592410.fallback
    · exact Q597870.fallback
    · exact Q596904.fallback
    · exact Q592620.fallback
    · exact Q590520.fallback
    · exact Q598920.fallback
    · exact Q594090.fallback
    · exact Q589260.fallback
    · exact Q592020.fallback
    · exact Q596904.fallback
    · exact Q594660.fallback
    · exact Q589380.fallback
    · exact Q593340.fallback
    · exact Q589050.fallback
    · exact Q592020.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N353
