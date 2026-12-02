import LowerUnified
import NumericFamily1_04
import RemainingLift1_04
namespace FM06.LowerSum1_285
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 285 = (183515242246611276092093091272193040696094731758995529247396934109377136818767499467775660829351119406263691707456734495907126734679/44966220710774958242231937949220262825615291808857161368851458842562735150533473114252573916825143744660734786459809920000000000000 : Rat) := by
  rw [ces_terms_cap 285 700 (by decide), primes_eq, entries_eq]
  exact s_0_286
end FM06.LowerSum1_285
namespace FM06.Lower.C1.N285
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 285 = base := by
  unfold coreData; simp only [show 285<NP by decide,ite_true,FM06.LowerSum1_285.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 152993≤q) (hi : q<156303) :
    sumDiv q (wList anchor) 0 ≤ 784726845396 ∨ Ankeny.Checker.checkGen q 285=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=784726845396) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q154770.fallback
    · exact Q155610.fallback
    · exact Q153510.fallback
    · exact Q155610.fallback
    · exact Q154560.fallback
    · exact Q156240.fallback
    · exact Q155400.fallback
    · exact Q154980.fallback
    · exact Q153510.fallback
    · exact Q155820.fallback
    · exact Q153720.fallback
    · exact Q154770.fallback
    · exact Q153300.fallback
    · exact Q154440.fallback
    · exact Q153120.fallback
    · exact Q153450.fallback
    · exact Q156090.fallback
    · exact Q155100.fallback
    · exact Q155760.fallback
    · exact Q154770.fallback
    · exact Q155610.fallback
    · exact Q155040.fallback
    · exact Q153510.fallback
    · exact Q154770.fallback
    · exact Q156156.fallback
    · exact Q153846.fallback
    · exact Q154770.fallback
    · exact Q155610.fallback
    · exact Q153510.fallback
    · exact Q154770.fallback
    · exact Q153300.fallback
    · exact Q155100.fallback
    · exact Q155760.fallback
    · exact Q154770.fallback
    · exact Q153510.fallback
    · exact Q154770.fallback
    · exact Q155610.fallback
    · exact Q153510.fallback
    · exact Q155400.fallback
    · exact Q154980.fallback
    · exact Q153510.fallback
    · exact Q153120.fallback
    · exact Q153450.fallback
    · exact Q155040.fallback
    · exact Q155610.fallback
    · exact Q155610.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N285
namespace FM06.LowerSum1_286
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 286 = (367351220447506236927709026240803747921778107963311073687645261869659856550450834458192369886211741207429357343165839271777073902933/89932441421549916484463875898440525651230583617714322737702917685125470301066946228505147833650287489321469572919619840000000000000 : Rat) := by
  rw [ces_terms_cap 286 700 (by decide), primes_eq, entries_eq]
  exact s_0_287
end FM06.LowerSum1_286
namespace FM06.Lower.C1.N286
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 286 = base := by
  unfold coreData; simp only [show 286<NP by decide,ite_true,FM06.LowerSum1_286.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 156303≤q) (hi : q<159529) :
    sumDiv q (wList anchor) 0 ≤ 787050810267 ∨ Ankeny.Checker.checkGen q 286=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=787050810267) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q157080.fallback
    · exact Q159390.fallback
    · exact Q157080.fallback
    · exact Q159390.fallback
    · exact Q158340.fallback
    · exact Q157080.fallback
    · exact Q159390.fallback
    · exact Q158340.fallback
    · exact Q157920.fallback
    · exact Q156870.fallback
    · exact Q157290.fallback
    · exact Q156450.fallback
    · exact Q158550.fallback
    · exact Q158130.fallback
    · exact Q158730.fallback
    · exact Q157080.fallback
    · exact Q156750.fallback
    · exact Q159390.fallback
    · exact Q158730.fallback
    · exact Q157410.fallback
    · exact Q156420.fallback
    · exact Q159120.fallback
    · exact Q158340.fallback
    · exact Q157170.fallback
    · exact Q158730.fallback
    · exact Q156780.fallback
    · exact Q158100.fallback
    · exact Q157320.fallback
    · exact Q159030.fallback
    · exact Q157290.fallback
    · exact Q156450.fallback
    · exact Q158550.fallback
    · exact Q157080.fallback
    · exact Q158004.fallback
    · exact Q159390.fallback
    · exact Q157542.fallback
    · exact Q157794.fallback
    · exact Q158340.fallback
    · exact Q157920.fallback
    · exact Q156870.fallback
    · exact Q157290.fallback
    · exact Q158730.fallback
    · exact Q157542.fallback
    · exact Q158730.fallback
    · exact Q157410.fallback
    · exact Q156420.fallback
    · exact Q158340.fallback
    · exact Q157170.fallback
    · exact Q158730.fallback
    · exact Q156780.fallback
    · exact Q158100.fallback
    · exact Q157320.fallback
    · exact Q159030.fallback
    · exact Q157080.fallback
    · exact Q159390.fallback
    · exact Q158340.fallback
    · exact Q158730.fallback
    · exact Q158340.fallback
    · exact Q157170.fallback
    · exact Q157320.fallback
    · exact Q157080.fallback
    · exact Q158004.fallback
    · exact Q159390.fallback
    · exact Q157794.fallback
    · exact Q157080.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N286
