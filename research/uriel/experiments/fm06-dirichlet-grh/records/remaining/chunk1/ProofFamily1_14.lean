import LowerUnified
import NumericFamily1_14
import RemainingLift1_14
namespace FM06.LowerSum1_305
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 305 = (929356060722836844144241873479057778239038243265052569242977914536982170611147278342790461127356423898680713429551109871591889456729949/223976745360370067004557282925066129134389768499917520778249116494804983784807229582092070679706040992155119971356313211520000000000000 : Rat) := by
  rw [ces_terms_cap 305 700 (by decide), primes_eq, entries_eq]
  exact s_0_306
end FM06.LowerSum1_305
namespace FM06.Lower.C1.N305
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 305 = base := by
  unfold coreData; simp only [show 305<NP by decide,ite_true,FM06.LowerSum1_305.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 230939≤q) (hi : q<235710) :
    sumDiv q (wList anchor) 0 ≤ 829463705969 ∨ Ankeny.Checker.checkGen q 305=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=829463705969) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q235620.fallback
    · exact Q233310.fallback
    · exact Q231000.fallback
    · exact Q233310.fallback
    · exact Q235620.fallback
    · exact Q232050.fallback
    · exact Q234780.fallback
    · exact Q232050.fallback
    · exact Q234780.fallback
    · exact Q232050.fallback
    · exact Q235620.fallback
    · exact Q231420.fallback
    · exact Q235410.fallback
    · exact Q231420.fallback
    · exact Q235410.fallback
    · exact Q231840.fallback
    · exact Q231420.fallback
    · exact Q234360.fallback
    · exact Q233100.fallback
    · exact Q232470.fallback
    · exact Q234780.fallback
    · exact Q233730.fallback
    · exact Q235410.fallback
    · exact Q232260.fallback
    · exact Q233310.fallback
    · exact Q231660.fallback
    · exact Q235620.fallback
    · exact Q231990.fallback
    · exact Q235290.fallback
    · exact Q235290.fallback
    · exact Q231990.fallback
    · exact Q233310.fallback
    · exact Q232050.fallback
    · exact Q233220.fallback
    · exact Q234780.fallback
    · exact Q231420.fallback
    · exact Q231990.fallback
    · exact Q235410.fallback
    · exact Q235290.fallback
    · exact Q233310.fallback
    · exact Q234234.fallback
    · exact Q235620.fallback
    · exact Q233310.fallback
    · exact Q232050.fallback
    · exact Q234780.fallback
    · exact Q231420.fallback
    · exact Q235410.fallback
    · exact Q231990.fallback
    · exact Q235290.fallback
    · exact Q231990.fallback
    · exact Q235620.fallback
    · exact Q232050.fallback
    · exact Q234780.fallback
    · exact Q231420.fallback
    · exact Q231990.fallback
    · exact Q235290.fallback
    · exact Q233220.fallback
    · exact Q235620.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N305
namespace FM06.LowerSum1_306
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 306 = (1860148235422627539774035651593054354886595522416389404948556901388536719020767643466212960061203298609884750735322002081064372550508523/447953490720740134009114565850132258268779536999835041556498232989609967569614459164184141359412081984310239942712626423040000000000000 : Rat) := by
  rw [ces_terms_cap 306 700 (by decide), primes_eq, entries_eq]
  exact s_0_307
end FM06.LowerSum1_306
namespace FM06.Lower.C1.N306
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 306 = base := by
  unfold coreData; simp only [show 306<NP by decide,ite_true,FM06.LowerSum1_306.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 235710≤q) (hi : q<240581) :
    sumDiv q (wList anchor) 0 ≤ 831568857365 ∨ Ankeny.Checker.checkGen q 306=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=831568857365) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q240240.fallback
    · exact Q237930.fallback
    · exact Q237930.fallback
    · exact Q240240.fallback
    · exact Q237510.fallback
    · exact Q237510.fallback
    · exact Q240240.fallback
    · exact Q239190.fallback
    · exact Q239400.fallback
    · exact Q236670.fallback
    · exact Q237510.fallback
    · exact Q236880.fallback
    · exact Q239190.fallback
    · exact Q238560.fallback
    · exact Q237930.fallback
    · exact Q235950.fallback
    · exact Q240240.fallback
    · exact Q238260.fallback
    · exact Q239250.fallback
    · exact Q237930.fallback
    · exact Q238680.fallback
    · exact Q237120.fallback
    · exact Q237510.fallback
    · exact Q239190.fallback
    · exact Q237930.fallback
    · exact Q240240.fallback
    · exact Q237930.fallback
    · exact Q238602.fallback
    · exact Q238602.fallback
    · exact Q237510.fallback
    · exact Q239190.fallback
    · exact Q238602.fallback
    · exact Q238560.fallback
    · exact Q238602.fallback
    · exact Q240240.fallback
    · exact Q237510.fallback
    · exact Q238602.fallback
    · exact Q240240.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C1.N306
