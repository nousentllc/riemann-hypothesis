import LowerUnified
import NumericFamily1_01
import RemainingLift1_01
namespace FM06.LowerSum1_279
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 279 = (1147769956323001482444694198596088888154109409567370749635370592423245007349599250078119836948640342070102948920136530111926199/282724625019019392139581869076998244694084049953203232831076913864936780243033292973432679330666245895280200611520000000000000 : Rat) := by
  rw [ces_terms_cap 279 700 (by decide), primes_eq, entries_eq]
  exact s_0_280
end FM06.LowerSum1_279
namespace FM06.Lower.C1.N279
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 279 = base := by
  unfold coreData; simp only [show 279<NP by decide,ite_true,FM06.LowerSum1_279.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 134823≤q) (hi : q<137738) :
    sumDiv q (wList anchor) 0 ≤ 771247118284 ∨ Ankeny.Checker.checkGen q 279=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=771247118284) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q136290.fallback
    · exact Q136500.fallback
    · exact Q135660.fallback
    · exact Q135660.fallback
    · exact Q135240.fallback
    · exact Q136710.fallback
    · exact Q135450.fallback
    · exact Q136290.fallback
    · exact Q137340.fallback
    · exact Q137550.fallback
    · exact Q136920.fallback
    · exact Q137280.fallback
    · exact Q136620.fallback
    · exact Q135300.fallback
    · exact Q136290.fallback
    · exact Q136950.fallback
    · exact Q135960.fallback
    · exact Q135630.fallback
    · exact Q137610.fallback
    · exact Q135720.fallback
    · exact Q135660.fallback
    · exact Q135150.fallback
    · exact Q136290.fallback
    · exact Q136950.fallback
    · exact Q135960.fallback
    · exact Q137340.fallback
    · exact Q137550.fallback
    · exact Q135630.fallback
    · exact Q137610.fallback
    · exact Q136920.fallback
    · exact Q136752.fallback
    · exact Q136290.fallback
    · exact Q134862.fallback
    · exact Q135408.fallback
    · exact Q135660.fallback
    · exact Q136290.fallback
    · exact Q137340.fallback
    · exact Q137550.fallback
    · exact Q136752.fallback
    · exact Q135300.fallback
    · exact Q136290.fallback
    · exact Q136950.fallback
    · exact Q135960.fallback
    · exact Q135720.fallback
    · exact Q135408.fallback
    · exact Q135150.fallback
    · exact Q136290.fallback
    · exact Q135660.fallback
    · exact Q136710.fallback
    · exact Q135450.fallback
    · exact Q136620.fallback
    · exact Q135720.fallback
    · exact Q135660.fallback
    · exact Q134862.fallback
    · exact Q135660.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N279
namespace FM06.LowerSum1_280
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 280 = (36760998027038260417700085380766672515578734249236871309942871471349071010547316238970090824071750265279619724880096346494460493/9047188000608620548466619810463943830210689598502503450594461243677976967777065375149845738581319868648966419568640000000000000 : Rat) := by
  rw [ces_terms_cap 280 700 (by decide), primes_eq, entries_eq]
  exact s_0_281
end FM06.LowerSum1_280
namespace FM06.Lower.C1.N280
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 280 = base := by
  unfold coreData; simp only [show 280<NP by decide,ite_true,FM06.LowerSum1_280.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 137738≤q) (hi : q<140717) :
    sumDiv q (wList anchor) 0 ≤ 773518299885 ∨ Ankeny.Checker.checkGen q 280=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=773518299885) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q138600.fallback
    · exact Q139230.fallback
    · exact Q139230.fallback
    · exact Q139650.fallback
    · exact Q140070.fallback
    · exact Q140070.fallback
    · exact Q139860.fallback
    · exact Q137760.fallback
    · exact Q138180.fallback
    · exact Q140700.fallback
    · exact Q137970.fallback
    · exact Q139440.fallback
    · exact Q140280.fallback
    · exact Q140490.fallback
    · exact Q140250.fallback
    · exact Q137940.fallback
    · exact Q139590.fallback
    · exact Q139920.fallback
    · exact Q140580.fallback
    · exact Q139230.fallback
    · exact Q138060.fallback
    · exact Q138450.fallback
    · exact Q138840.fallback
    · exact Q140220.fallback
    · exact Q140070.fallback
    · exact Q139440.fallback
    · exact Q138840.fallback
    · exact Q140280.fallback
    · exact Q138138.fallback
    · exact Q140448.fallback
    · exact Q138138.fallback
    · exact Q139062.fallback
    · exact Q139230.fallback
    · exact Q138138.fallback
    · exact Q140070.fallback
    · exact Q139062.fallback
    · exact Q137970.fallback
    · exact Q139440.fallback
    · exact Q138138.fallback
    · exact Q139062.fallback
    · exact Q139590.fallback
    · exact Q139920.fallback
    · exact Q140580.fallback
    · exact Q138060.fallback
    · exact Q138450.fallback
    · exact Q138840.fallback
    · exact Q140220.fallback
    · exact Q140070.fallback
    · exact Q139230.fallback
    · exact Q140070.fallback
    · exact Q139860.fallback
    · exact Q138180.fallback
    · exact Q139230.fallback
    · exact Q140070.fallback
    · exact Q138138.fallback
    · exact Q140448.fallback
    · exact Q138138.fallback
    · exact Q139230.fallback
    · exact Q138138.fallback
    · exact Q139230.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N280
