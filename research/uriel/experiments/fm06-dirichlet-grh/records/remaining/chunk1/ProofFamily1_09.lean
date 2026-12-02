import LowerUnified
import NumericFamily1_09
import RemainingLift1_09
namespace FM06.LowerSum1_295
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 295 = (921907740774567716100531995202934518696549684261612136403046929312250855249574997751715824368270356972712287902038340458177285169664199/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 295 700 (by decide), primes_eq, entries_eq]
  exact s_0_296
end FM06.LowerSum1_295
namespace FM06.Lower.C1.N295
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 295 = base := by
  unfold coreData; simp only [show 295<NP by decide,ite_true,FM06.LowerSum1_295.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 188232≤q) (hi : q<192306) :
    sumDiv q (wList anchor) 0 ≤ 807174349007 ∨ Ankeny.Checker.checkGen q 295=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=807174349007) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q189420.fallback
    · exact Q191730.fallback
    · exact Q189420.fallback
    · exact Q191730.fallback
    · exact Q188370.fallback
    · exact Q188370.fallback
    · exact Q191100.fallback
    · exact Q189210.fallback
    · exact Q191520.fallback
    · exact Q188370.fallback
    · exact Q188790.fallback
    · exact Q188790.fallback
    · exact Q189420.fallback
    · exact Q189630.fallback
    · exact Q189210.fallback
    · exact Q192150.fallback
    · exact Q191730.fallback
    · exact Q190890.fallback
    · exact Q189840.fallback
    · exact Q190260.fallback
    · exact Q190050.fallback
    · exact Q190680.fallback
    · exact Q188760.fallback
    · exact Q190740.fallback
    · exact Q189750.fallback
    · exact Q191400.fallback
    · exact Q189420.fallback
    · exact Q191730.fallback
    · exact Q192270.fallback
    · exact Q188370.fallback
    · exact Q192270.fallback
    · exact Q191880.fallback
    · exact Q192270.fallback
    · exact Q189210.fallback
    · exact Q188790.fallback
    · exact Q190890.fallback
    · exact Q189840.fallback
    · exact Q190260.fallback
    · exact Q192192.fallback
    · exact Q188496.fallback
    · exact Q191268.fallback
    · exact Q189420.fallback
    · exact Q191730.fallback
    · exact Q188370.fallback
    · exact Q189210.fallback
    · exact Q188790.fallback
    · exact Q190890.fallback
    · exact Q192270.fallback
    · exact Q189210.fallback
    · exact Q188790.fallback
    · exact Q190190.fallback
    · exact Q190190.fallback
    · exact Q189420.fallback
    · exact Q190190.fallback
    · exact Q188370.fallback
    · exact Q189210.fallback
    · exact Q188790.fallback
    · exact Q190190.fallback
    · exact Q191400.fallback
    · exact Q192270.fallback
    · exact Q190190.fallback
    · exact Q190190.fallback
    · exact Q190190.fallback
    · exact Q191268.fallback
    · exact Q190190.fallback
    · exact Q188370.fallback
    · exact Q190190.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N295
namespace FM06.LowerSum1_296
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 296 = (7381401757505250064083530320742983160816881286244381772349183408804879953308166321419882714436760829869320924259256438992692482188543467/1791813962882960536036458263400529033075118147999340166225992931958439870278457836656736565437648327937240959770850505692160000000000000 : Rat) := by
  rw [ces_terms_cap 296 700 (by decide), primes_eq, entries_eq]
  exact s_0_297
end FM06.LowerSum1_296
namespace FM06.Lower.C1.N296
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 296 = base := by
  unfold coreData; simp only [show 296<NP by decide,ite_true,FM06.LowerSum1_296.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 192306≤q) (hi : q<196087) :
    sumDiv q (wList anchor) 0 ≤ 809513188328 ∨ Ankeny.Checker.checkGen q 296=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=809513188328) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q194040.fallback
    · exact Q193830.fallback
    · exact Q192780.fallback
    · exact Q195510.fallback
    · exact Q193200.fallback
    · exact Q194880.fallback
    · exact Q195300.fallback
    · exact Q194250.fallback
    · exact Q193830.fallback
    · exact Q194670.fallback
    · exact Q192570.fallback
    · exact Q192360.fallback
    · exact Q195720.fallback
    · exact Q193050.fallback
    · exact Q194370.fallback
    · exact Q194370.fallback
    · exact Q195360.fallback
    · exact Q192390.fallback
    · exact Q192660.fallback
    · exact Q193440.fallback
    · exact Q193830.fallback
    · exact Q193800.fallback
    · exact Q194370.fallback
    · exact Q194670.fallback
    · exact Q192570.fallback
    · exact Q193116.fallback
    · exact Q194922.fallback
    · exact Q193830.fallback
    · exact Q193830.fallback
    · exact Q194670.fallback
    · exact Q194370.fallback
    · exact Q193830.fallback
    · exact Q194370.fallback
    · exact Q193830.fallback
    · exact Q194250.fallback
    · exact Q194370.fallback
    · exact Q194370.fallback
    · exact Q193800.fallback
    · exact Q194922.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N296
