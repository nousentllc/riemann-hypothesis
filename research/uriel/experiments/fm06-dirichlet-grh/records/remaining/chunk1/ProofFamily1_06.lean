import LowerUnified
import NumericFamily1_06
import RemainingLift1_06
namespace FM06.LowerSum1_289
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 289 = (184150055277235039667508546615967799363654263325511268660237754760996491234642440363798773584145013419702892700399142108843920118779/44966220710774958242231937949220262825615291808857161368851458842562735150533473114252573916825143744660734786459809920000000000000 : Rat) := by
  rw [ces_terms_cap 289 700 (by decide), primes_eq, entries_eq]
  exact s_0_290
end FM06.LowerSum1_289
namespace FM06.Lower.C1.N289
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 289 = base := by
  unfold coreData; simp only [show 289<NP by decide,ite_true,FM06.LowerSum1_289.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 166346≤q) (hi : q<169780) :
    sumDiv q (wList anchor) 0 ≤ 793792434717 ∨ Ankeny.Checker.checkGen q 289=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=793792434717) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q168630.fallback
    · exact Q169260.fallback
    · exact Q166530.fallback
    · exact Q166530.fallback
    · exact Q169260.fallback
    · exact Q167790.fallback
    · exact Q167580.fallback
    · exact Q169050.fallback
    · exact Q169260.fallback
    · exact Q167790.fallback
    · exact Q166950.fallback
    · exact Q166530.fallback
    · exact Q168840.fallback
    · exact Q168630.fallback
    · exact Q168210.fallback
    · exact Q169680.fallback
    · exact Q167160.fallback
    · exact Q169470.fallback
    · exact Q167310.fallback
    · exact Q168300.fallback
    · exact Q169290.fallback
    · exact Q166980.fallback
    · exact Q168630.fallback
    · exact Q169650.fallback
    · exact Q169260.fallback
    · exact Q167700.fallback
    · exact Q166530.fallback
    · exact Q167790.fallback
    · exact Q168210.fallback
    · exact Q168168.fallback
    · exact Q166782.fallback
    · exact Q168630.fallback
    · exact Q167076.fallback
    · exact Q169260.fallback
    · exact Q166530.fallback
    · exact Q167790.fallback
    · exact Q168840.fallback
    · exact Q168630.fallback
    · exact Q168210.fallback
    · exact Q169680.fallback
    · exact Q168630.fallback
    · exact Q167700.fallback
    · exact Q166530.fallback
    · exact Q167790.fallback
    · exact Q168630.fallback
    · exact Q169260.fallback
    · exact Q166530.fallback
    · exact Q167790.fallback
    · exact Q169650.fallback
    · exact Q169260.fallback
    · exact Q168168.fallback
    · exact Q167076.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N289
namespace FM06.LowerSum1_290
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 290 = (12532912866851076005142947549857971846869730613460900224506855720189746788903569251290479110128468599257030722642056735246640714510897/3057703008332697160471771780546977872141839843002286973081899201294265990236276171769175026344109774636929965479267074560000000000000 : Rat) := by
  rw [ces_terms_cap 290 700 (by decide), primes_eq, entries_eq]
  exact s_0_291
end FM06.LowerSum1_290
namespace FM06.Lower.C1.N290
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 290 = base := by
  unfold coreData; simp only [show 290<NP by decide,ite_true,FM06.LowerSum1_290.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 169780≤q) (hi : q<173285) :
    sumDiv q (wList anchor) 0 ≤ 796089958417 ∨ Ankeny.Checker.checkGen q 290=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=796089958417) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q170940.fallback
    · exact Q170940.fallback
    · exact Q173250.fallback
    · exact Q171990.fallback
    · exact Q171360.fallback
    · exact Q171570.fallback
    · exact Q170520.fallback
    · exact Q170940.fallback
    · exact Q172200.fallback
    · exact Q171570.fallback
    · exact Q173040.fallback
    · exact Q172620.fallback
    · exact Q171150.fallback
    · exact Q170730.fallback
    · exact Q171600.fallback
    · exact Q172260.fallback
    · exact Q170940.fallback
    · exact Q170280.fallback
    · exact Q170610.fallback
    · exact Q172380.fallback
    · exact Q170430.fallback
    · exact Q170430.fallback
    · exact Q173160.fallback
    · exact Q170430.fallback
    · exact Q171570.fallback
    · exact Q172620.fallback
    · exact Q171150.fallback
    · exact Q172788.fallback
    · exact Q170016.fallback
    · exact Q171864.fallback
    · exact Q170940.fallback
    · exact Q171570.fallback
    · exact Q171570.fallback
    · exact Q173040.fallback
    · exact Q170940.fallback
    · exact Q170610.fallback
    · exact Q170430.fallback
    · exact Q171570.fallback
    · exact Q170170.fallback
    · exact Q170170.fallback
    · exact Q170940.fallback
    · exact Q170170.fallback
    · exact Q171570.fallback
    · exact Q170940.fallback
    · exact Q172200.fallback
    · exact Q170170.fallback
    · exact Q172260.fallback
    · exact Q170430.fallback
    · exact Q170430.fallback
    · exact Q170430.fallback
    · exact Q170170.fallback
    · exact Q170016.fallback
    · exact Q170170.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N290
