import LowerUnified
import NumericFamily2_03
import RemainingLift2_03
namespace FM06.LowerSum2_317
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 317 = (4442683893025558219600771554201947691718639619776839052066950857749731616247596772635583501206909614546383432325921339320006976374436671747595679/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 317 700 (by decide), primes_eq, entries_eq]
  exact s_0_318
end FM06.LowerSum2_317
namespace FM06.Lower.C2.N317
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 317 = base := by
  unfold coreData; simp only [show 317<NP by decide,ite_true,FM06.LowerSum2_317.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 293800≤q) (hi : q<299582) :
    sumDiv q (wList anchor) 0 ≤ 855886378229 ∨ Ankeny.Checker.checkGen q 317=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=855886378229) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q297990.fallback
    · exact Q295680.fallback
    · exact Q297990.fallback
    · exact Q297570.fallback
    · exact Q294840.fallback
    · exact Q297570.fallback
    · exact Q296310.fallback
    · exact Q295260.fallback
    · exact Q295260.fallback
    · exact Q299250.fallback
    · exact Q299460.fallback
    · exact Q294630.fallback
    · exact Q294630.fallback
    · exact Q299460.fallback
    · exact Q298410.fallback
    · exact Q299460.fallback
    · exact Q295260.fallback
    · exact Q297990.fallback
    · exact Q296100.fallback
    · exact Q294630.fallback
    · exact Q296310.fallback
    · exact Q297570.fallback
    · exact Q296010.fallback
    · exact Q297330.fallback
    · exact Q294690.fallback
    · exact Q296010.fallback
    · exact Q296670.fallback
    · exact Q296670.fallback
    · exact Q297990.fallback
    · exact Q294690.fallback
    · exact Q297330.fallback
    · exact Q296010.fallback
    · exact Q297570.fallback
    · exact Q297330.fallback
    · exact Q296310.fallback
    · exact Q295260.fallback
    · exact Q294690.fallback
    · exact Q299460.fallback
    · exact Q294630.fallback
    · exact Q296670.fallback
    · exact Q298452.fallback
    · exact Q298452.fallback
    · exact Q297990.fallback
    · exact Q297570.fallback
    · exact Q298452.fallback
    · exact Q296310.fallback
    · exact Q295260.fallback
    · exact Q299460.fallback
    · exact Q294630.fallback
    · exact Q296010.fallback
    · exact Q298452.fallback
    · exact Q297330.fallback
    · exact Q294690.fallback
    · exact Q296670.fallback
    · exact Q296670.fallback
    · exact Q297990.fallback
    · exact Q295260.fallback
    · exact Q299460.fallback
    · exact Q296010.fallback
    · exact Q298452.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N317
namespace FM06.LowerSum2_318
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 318 = (8892149172928603407669416116040946343604799729495134811552658912155856033045793502715468248953308028655161358930177275640817333987121120338425233/2121804146685839859540131554051923217402360533935477612157171419549797011736919616830927937020078344807345011321094131197478890163840000000000000 : Rat) := by
  rw [ces_terms_cap 318 700 (by decide), primes_eq, entries_eq]
  exact s_0_319
end FM06.LowerSum2_318
namespace FM06.Lower.C2.N318
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 318 = base := by
  unfold coreData; simp only [show 318<NP by decide,ite_true,FM06.LowerSum2_318.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 299582≤q) (hi : q<305478) :
    sumDiv q (wList anchor) 0 ≤ 858106772100 ∨ Ankeny.Checker.checkGen q 318=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=858106772100) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q300300.fallback
    · exact Q302610.fallback
    · exact Q300300.fallback
    · exact Q302610.fallback
    · exact Q304920.fallback
    · exact Q303030.fallback
    · exact Q300300.fallback
    · exact Q303030.fallback
    · exact Q299880.fallback
    · exact Q303450.fallback
    · exact Q303240.fallback
    · exact Q304290.fallback
    · exact Q304500.fallback
    · exact Q303030.fallback
    · exact Q301350.fallback
    · exact Q302610.fallback
    · exact Q304590.fallback
    · exact Q300300.fallback
    · exact Q304590.fallback
    · exact Q302940.fallback
    · exact Q300960.fallback
    · exact Q304590.fallback
    · exact Q302610.fallback
    · exact Q304980.fallback
    · exact Q303810.fallback
    · exact Q304980.fallback
    · exact Q303030.fallback
    · exact Q303810.fallback
    · exact Q304590.fallback
    · exact Q300390.fallback
    · exact Q304980.fallback
    · exact Q300390.fallback
    · exact Q300390.fallback
    · exact Q303810.fallback
    · exact Q300300.fallback
    · exact Q302610.fallback
    · exact Q300846.fallback
    · exact Q300846.fallback
    · exact Q303030.fallback
    · exact Q300846.fallback
    · exact Q304590.fallback
    · exact Q304980.fallback
    · exact Q300846.fallback
    · exact Q303810.fallback
    · exact Q300390.fallback
    · exact Q303810.fallback
    · exact Q300300.fallback
    · exact Q303030.fallback
    · exact Q304980.fallback
    · exact Q300300.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N318
