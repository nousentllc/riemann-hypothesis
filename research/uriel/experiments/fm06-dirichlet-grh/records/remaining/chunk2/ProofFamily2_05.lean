import LowerUnified
import NumericFamily2_05
import RemainingLift2_05
namespace FM06.LowerSum2_321
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 321 = (4456119911885625858060482559987506603452418534427201874242432406265201464067477062151395316780476208071875327531593624966458535463301425866900179/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 321 700 (by decide), primes_eq, entries_eq]
  exact s_0_322
end FM06.LowerSum2_321
namespace FM06.Lower.C2.N321
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 321 = base := by
  unfold coreData; simp only [show 321<NP by decide,ite_true,FM06.LowerSum2_321.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 317930≤q) (hi : q<324503) :
    sumDiv q (wList anchor) 0 ≤ 864594843063 ∨ Ankeny.Checker.checkGen q 321=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=864594843063) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q318780.fallback
    · exact Q321090.fallback
    · exact Q318780.fallback
    · exact Q321090.fallback
    · exact Q323400.fallback
    · exact Q322140.fallback
    · exact Q319410.fallback
    · exact Q322140.fallback
    · exact Q321300.fallback
    · exact Q319200.fallback
    · exact Q323190.fallback
    · exact Q323610.fallback
    · exact Q318780.fallback
    · exact Q323610.fallback
    · exact Q322770.fallback
    · exact Q318990.fallback
    · exact Q318570.fallback
    · exact Q318570.fallback
    · exact Q322770.fallback
    · exact Q322140.fallback
    · exact Q323610.fallback
    · exact Q321090.fallback
    · exact Q321750.fallback
    · exact Q319770.fallback
    · exact Q319770.fallback
    · exact Q318780.fallback
    · exact Q321090.fallback
    · exact Q318630.fallback
    · exact Q318630.fallback
    · exact Q322140.fallback
    · exact Q319770.fallback
    · exact Q318630.fallback
    · exact Q323610.fallback
    · exact Q322770.fallback
    · exact Q318570.fallback
    · exact Q318318.fallback
    · exact Q322014.fallback
    · exact Q318780.fallback
    · exact Q322014.fallback
    · exact Q318318.fallback
    · exact Q321090.fallback
    · exact Q321594.fallback
    · exact Q321594.fallback
    · exact Q318318.fallback
    · exact Q322140.fallback
    · exact Q322014.fallback
    · exact Q321594.fallback
    · exact Q323610.fallback
    · exact Q322770.fallback
    · exact Q318570.fallback
    · exact Q318318.fallback
    · exact Q319770.fallback
    · exact Q322014.fallback
    · exact Q321594.fallback
    · exact Q318630.fallback
    · exact Q322014.fallback
    · exact Q318780.fallback
    · exact Q319770.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N321
namespace FM06.LowerSum2_322
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 322 = (8918853516284670103375201748599271242649569857587579237040187251784135756953125012154517878183344667925708622113184322215409530912891868901221983/2121804146685839859540131554051923217402360533935477612157171419549797011736919616830927937020078344807345011321094131197478890163840000000000000 : Rat) := by
  rw [ces_terms_cap 322 700 (by decide), primes_eq, entries_eq]
  exact s_0_323
end FM06.LowerSum2_322
namespace FM06.Lower.C2.N322
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 322 = base := by
  unfold coreData; simp only [show 322<NP by decide,ite_true,FM06.LowerSum2_322.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 324503≤q) (hi : q<330890) :
    sumDiv q (wList anchor) 0 ≤ 866815325756 ∨ Ankeny.Checker.checkGen q 322=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=866815325756) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q330330.fallback
    · exact Q325710.fallback
    · exact Q328020.fallback
    · exact Q325710.fallback
    · exact Q328020.fallback
    · exact Q330330.fallback
    · exact Q324870.fallback
    · exact Q324870.fallback
    · exact Q327600.fallback
    · exact Q330330.fallback
    · exact Q328440.fallback
    · exact Q324870.fallback
    · exact Q328440.fallback
    · exact Q327180.fallback
    · exact Q328440.fallback
    · exact Q328860.fallback
    · exact Q325500.fallback
    · exact Q326340.fallback
    · exact Q327180.fallback
    · exact Q325710.fallback
    · exact Q328020.fallback
    · exact Q326040.fallback
    · exact Q326040.fallback
    · exact Q330330.fallback
    · exact Q325380.fallback
    · exact Q326040.fallback
    · exact Q326370.fallback
    · exact Q325380.fallback
    · exact Q326370.fallback
    · exact Q325710.fallback
    · exact Q328020.fallback
    · exact Q324870.fallback
    · exact Q326040.fallback
    · exact Q328440.fallback
    · exact Q325380.fallback
    · exact Q327180.fallback
    · exact Q326370.fallback
    · exact Q330330.fallback
    · exact Q324786.fallback
    · exact Q329406.fallback
    · exact Q329406.fallback
    · exact Q324786.fallback
    · exact Q325710.fallback
    · exact Q328020.fallback
    · exact Q324870.fallback
    · exact Q328440.fallback
    · exact Q324786.fallback
    · exact Q327180.fallback
    · exact Q329406.fallback
    · exact Q326040.fallback
    · exact Q325380.fallback
    · exact Q324786.fallback
    · exact Q329406.fallback
    · exact Q326370.fallback
    · exact Q327180.fallback
    · exact Q330330.fallback
    · exact Q325710.fallback
    · exact Q324870.fallback
    · exact Q328440.fallback
    · exact Q327180.fallback
    · exact Q326040.fallback
    · exact Q325380.fallback
    · exact Q330330.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N322
