import LowerUnified
import NumericFamily1_05
import RemainingLift1_05
namespace FM06.LowerSum1_287
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 287 = (183834860654015923606544426802421098631503624829941607105081598165680261254634847758630503313907627019301895691708225436915372881029/44966220710774958242231937949220262825615291808857161368851458842562735150533473114252573916825143744660734786459809920000000000000 : Rat) := by
  rw [ces_terms_cap 287 700 (by decide), primes_eq, entries_eq]
  exact s_0_288
end FM06.LowerSum1_287
namespace FM06.Lower.C1.N287
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 287 = base := by
  unfold coreData; simp only [show 287<NP by decide,ite_true,FM06.LowerSum1_287.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 159529≤q) (hi : q<162822) :
    sumDiv q (wList anchor) 0 ≤ 789366461299 ∨ Ankeny.Checker.checkGen q 287=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=789366461299) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q161700.fallback
    · exact Q161070.fallback
    · exact Q160650.fallback
    · exact Q159600.fallback
    · exact Q162750.fallback
    · exact Q162540.fallback
    · exact Q161070.fallback
    · exact Q160230.fallback
    · exact Q160020.fallback
    · exact Q160440.fallback
    · exact Q162120.fallback
    · exact Q161910.fallback
    · exact Q162690.fallback
    · exact Q162690.fallback
    · exact Q162360.fallback
    · exact Q161040.fallback
    · exact Q160050.fallback
    · exact Q161460.fallback
    · exact Q159900.fallback
    · exact Q161070.fallback
    · exact Q162690.fallback
    · exact Q161070.fallback
    · exact Q161040.fallback
    · exact Q160050.fallback
    · exact Q160230.fallback
    · exact Q160020.fallback
    · exact Q162162.fallback
    · exact Q160776.fallback
    · exact Q161070.fallback
    · exact Q162792.fallback
    · exact Q161070.fallback
    · exact Q160230.fallback
    · exact Q160020.fallback
    · exact Q162690.fallback
    · exact Q161040.fallback
    · exact Q160050.fallback
    · exact Q159900.fallback
    · exact Q161070.fallback
    · exact Q161070.fallback
    · exact Q162690.fallback
    · exact Q162690.fallback
    · exact Q161460.fallback
    · exact Q162690.fallback
    · exact Q160776.fallback
    · exact Q162792.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N287
namespace FM06.LowerSum1_288
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 288 = (5887776165712416474388234470239419406852090134848110993442618322193234497049548142881377778717188768490765558551978487213922496176803/1438919062744798663751422014375048410419689337883429163803246682962007524817071139656082365338404599829143513166713917440000000000000 : Rat) := by
  rw [ces_terms_cap 288 700 (by decide), primes_eq, entries_eq]
  exact s_0_289
end FM06.LowerSum1_288
namespace FM06.Lower.C1.N288
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 288 = base := by
  unfold coreData; simp only [show 288<NP by decide,ite_true,FM06.LowerSum1_288.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 162822≤q) (hi : q<166346) :
    sumDiv q (wList anchor) 0 ≤ 791493557861 ∨ Ankeny.Checker.checkGen q 288=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=791493557861) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q164010.fallback
    · exact Q164010.fallback
    · exact Q166320.fallback
    · exact Q163800.fallback
    · exact Q164220.fallback
    · exact Q163590.fallback
    · exact Q164220.fallback
    · exact Q164430.fallback
    · exact Q163170.fallback
    · exact Q163590.fallback
    · exact Q164010.fallback
    · exact Q165900.fallback
    · exact Q162960.fallback
    · exact Q166110.fallback
    · exact Q165060.fallback
    · exact Q164850.fallback
    · exact Q165480.fallback
    · exact Q165690.fallback
    · exact Q163020.fallback
    · exact Q163020.fallback
    · exact Q163680.fallback
    · exact Q164010.fallback
    · exact Q164340.fallback
    · exact Q165750.fallback
    · exact Q163020.fallback
    · exact Q164970.fallback
    · exact Q165360.fallback
    · exact Q164730.fallback
    · exact Q164220.fallback
    · exact Q165300.fallback
    · exact Q163590.fallback
    · exact Q164340.fallback
    · exact Q166110.fallback
    · exact Q165060.fallback
    · exact Q164850.fallback
    · exact Q164934.fallback
    · exact Q164010.fallback
    · exact Q165984.fallback
    · exact Q163254.fallback
    · exact Q164220.fallback
    · exact Q163590.fallback
    · exact Q164010.fallback
    · exact Q165900.fallback
    · exact Q162960.fallback
    · exact Q166110.fallback
    · exact Q163020.fallback
    · exact Q164010.fallback
    · exact Q164340.fallback
    · exact Q164970.fallback
    · exact Q165360.fallback
    · exact Q164730.fallback
    · exact Q164220.fallback
    · exact Q165300.fallback
    · exact Q163590.fallback
    · exact Q164010.fallback
    · exact Q164220.fallback
    · exact Q163590.fallback
    · exact Q164430.fallback
    · exact Q163590.fallback
    · exact Q163020.fallback
    · exact Q163680.fallback
    · exact Q164730.fallback
    · exact Q164220.fallback
    · exact Q165300.fallback
    · exact Q164934.fallback
    · exact Q165984.fallback
    · exact Q163254.fallback
    · exact Q164220.fallback
    · exact Q163020.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N288
