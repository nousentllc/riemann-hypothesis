import LowerUnified
import NumericFamily1_02
import RemainingLift1_02
namespace FM06.LowerSum1_281
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 281 = (646179295318104287415363625510215938455262648184697617551463710925046771268079686820362309825169948409669244873367188324851298213/158891239260688898382445010421273013518075236073700216851065225592094470496584710651069165783834430193147472743674240000000000000 : Rat) := by
  rw [ces_terms_cap 281 700 (by decide), primes_eq, entries_eq]
  exact s_0_282
end FM06.LowerSum1_281
namespace FM06.Lower.C1.N281
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 281 = base := by
  unfold coreData; simp only [show 281<NP by decide,ite_true,FM06.LowerSum1_281.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 140717≤q) (hi : q<143620) :
    sumDiv q (wList anchor) 0 ≤ 775780858888 ∨ Ankeny.Checker.checkGen q 281=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=775780858888) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q143220.fallback
    · exact Q140910.fallback
    · exact Q140910.fallback
    · exact Q143220.fallback
    · exact Q141960.fallback
    · exact Q142800.fallback
    · exact Q143220.fallback
    · exact Q140910.fallback
    · exact Q142590.fallback
    · exact Q142380.fallback
    · exact Q143010.fallback
    · exact Q141570.fallback
    · exact Q143550.fallback
    · exact Q143220.fallback
    · exact Q141900.fallback
    · exact Q140910.fallback
    · exact Q141240.fallback
    · exact Q140790.fallback
    · exact Q143520.fallback
    · exact Q142740.fallback
    · exact Q142350.fallback
    · exact Q140760.fallback
    · exact Q142290.fallback
    · exact Q141360.fallback
    · exact Q142350.fallback
    · exact Q142590.fallback
    · exact Q141240.fallback
    · exact Q142380.fallback
    · exact Q141372.fallback
    · exact Q143220.fallback
    · exact Q140910.fallback
    · exact Q142506.fallback
    · exact Q142590.fallback
    · exact Q142380.fallback
    · exact Q141900.fallback
    · exact Q140910.fallback
    · exact Q142506.fallback
    · exact Q142740.fallback
    · exact Q142350.fallback
    · exact Q142290.fallback
    · exact Q141360.fallback
    · exact Q143220.fallback
    · exact Q140910.fallback
    · exact Q143550.fallback
    · exact Q143220.fallback
    · exact Q143520.fallback
    · exact Q140760.fallback
    · exact Q142290.fallback
    · exact Q141372.fallback
    · exact Q142506.fallback
    · exact Q141570.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N281
namespace FM06.LowerSum1_282
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 282 = (60794581374821828354267828695114299153892996671393356344171308864951252884669478401013453584137596533812006813777889799428445235397/14935776490504756447949830979599663270699072190927820384000131205656880226678962801200501583680436438155862437905378560000000000000 : Rat) := by
  rw [ces_terms_cap 282 700 (by decide), primes_eq, entries_eq]
  exact s_0_283
end FM06.LowerSum1_282
namespace FM06.Lower.C1.N282
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 282 = base := by
  unfold coreData; simp only [show 282<NP by decide,ite_true,FM06.LowerSum1_282.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 143620≤q) (hi : q<146727) :
    sumDiv q (wList anchor) 0 ≤ 778049074239 ∨ Ankeny.Checker.checkGen q 282=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=778049074239) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q145530.fallback
    · exact Q144690.fallback
    · exact Q146370.fallback
    · exact Q143640.fallback
    · exact Q144900.fallback
    · exact Q146160.fallback
    · exact Q146370.fallback
    · exact Q144480.fallback
    · exact Q144690.fallback
    · exact Q143850.fallback
    · exact Q145950.fallback
    · exact Q145320.fallback
    · exact Q144270.fallback
    · exact Q145860.fallback
    · exact Q145860.fallback
    · exact Q144210.fallback
    · exact Q144210.fallback
    · exact Q146520.fallback
    · exact Q144540.fallback
    · exact Q143880.fallback
    · exact Q145860.fallback
    · exact Q145080.fallback
    · exact Q144300.fallback
    · exact Q143910.fallback
    · exact Q146640.fallback
    · exact Q144690.fallback
    · exact Q145350.fallback
    · exact Q146370.fallback
    · exact Q143820.fallback
    · exact Q144210.fallback
    · exact Q144540.fallback
    · exact Q143880.fallback
    · exact Q143850.fallback
    · exact Q145950.fallback
    · exact Q145320.fallback
    · exact Q144144.fallback
    · exact Q145236.fallback
    · exact Q144690.fallback
    · exact Q146370.fallback
    · exact Q144690.fallback
    · exact Q143850.fallback
    · exact Q145950.fallback
    · exact Q145860.fallback
    · exact Q144210.fallback
    · exact Q144540.fallback
    · exact Q145080.fallback
    · exact Q144300.fallback
    · exact Q143910.fallback
    · exact Q146640.fallback
    · exact Q144690.fallback
    · exact Q145350.fallback
    · exact Q146370.fallback
    · exact Q143820.fallback
    · exact Q144210.fallback
    · exact Q144690.fallback
    · exact Q146370.fallback
    · exact Q146370.fallback
    · exact Q144480.fallback
    · exact Q145860.fallback
    · exact Q144210.fallback
    · exact Q144210.fallback
    · exact Q146520.fallback
    · exact Q145080.fallback
    · exact Q145350.fallback
    · exact Q144210.fallback
    · exact Q145236.fallback
    · exact Q145860.fallback
    · exact Q145860.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N282
