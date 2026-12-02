import LowerUnified
import NumericFamily3_15
import RemainingLift3_15
namespace FM06.LowerSum3_376
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 376 = (216660926767771514466792541967331880204052173986303111141562833315353973933193453030456279408472943119370393348996478975298800296572671992466038082175498197052643938183111/49731507237303498964316401564595850776588590840353840992068437826303678276915143243125043470873913468122529636791454423188211949111412186202417548604999137280000000000000 : Rat) := by
  rw [ces_terms_cap 376 700 (by decide), primes_eq, entries_eq]
  exact s_0_377
end FM06.LowerSum3_376
namespace FM06.Lower.C3.N376
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 376 = base := by
  unfold coreData; simp only [show 376<NP by decide,ite_true,FM06.LowerSum3_376.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 901765≤q) (hi : q<917740) :
    sumDiv q (wList anchor) 0 ≤ 983455670876 ∨ Ankeny.Checker.checkGen q 376=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=983455670876) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q903210.fallback
    · exact Q903210.fallback
    · exact Q912450.fallback
    · exact Q907830.fallback
    · exact Q910140.fallback
    · exact Q909090.fallback
    · exact Q914550.fallback
    · exact Q906360.fallback
    · exact Q911820.fallback
    · exact Q903210.fallback
    · exact Q917700.fallback
    · exact Q908040.fallback
    · exact Q908040.fallback
    · exact Q914550.fallback
    · exact Q912450.fallback
    · exact Q906360.fallback
    · exact Q907830.fallback
    · exact Q911820.fallback
    · exact Q903210.fallback
    · exact Q912450.fallback
    · exact Q914940.fallback
    · exact Q909090.fallback
    · exact Q914550.fallback
    · exact Q906360.fallback
    · exact Q908040.fallback
    · exact Q912912.fallback
    · exact Q903210.fallback
    · exact Q909090.fallback
    · exact Q914550.fallback
    · exact Q903210.fallback
    · exact Q917700.fallback
    · exact Q908040.fallback
    · exact Q912912.fallback
    · exact Q903210.fallback
    · exact Q914940.fallback
    · exact Q903210.fallback
    · exact Q903210.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N376
namespace FM06.LowerSum3_377
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 377 = (288287405318941671211772817050315842166386694680814880312394578678565501992300942780098833335828200496902655016168107546804590102230373937992654659796525637553021876993/66132323453861035856803725484834907947591211223874788553282497109446380687387158567985430147438714718248044729775870243601345677009856630588321208251328640000000000000 : Rat) := by
  rw [ces_terms_cap 377 700 (by decide), primes_eq, entries_eq]
  exact s_0_378
end FM06.LowerSum3_377
namespace FM06.Lower.C3.N377
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 377 = base := by
  unfold coreData; simp only [show 377<NP by decide,ite_true,FM06.LowerSum3_377.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 917740≤q) (hi : q<934910) :
    sumDiv q (wList anchor) 0 ≤ 985576315249 ∨ Ankeny.Checker.checkGen q 377=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=985576315249) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q930930.fallback
    · exact Q921690.fallback
    · exact Q930930.fallback
    · exact Q928620.fallback
    · exact Q933240.fallback
    · exact Q919380.fallback
    · exact Q928200.fallback
    · exact Q933660.fallback
    · exact Q930930.fallback
    · exact Q925470.fallback
    · exact Q931770.fallback
    · exact Q924630.fallback
    · exact Q921060.fallback
    · exact Q925680.fallback
    · exact Q928620.fallback
    · exact Q933240.fallback
    · exact Q925470.fallback
    · exact Q930930.fallback
    · exact Q922350.fallback
    · exact Q922350.fallback
    · exact Q928620.fallback
    · exact Q933240.fallback
    · exact Q922350.fallback
    · exact Q931770.fallback
    · exact Q924630.fallback
    · exact Q921060.fallback
    · exact Q925680.fallback
    · exact Q918918.fallback
    · exact Q930930.fallback
    · exact Q930930.fallback
    · exact Q928620.fallback
    · exact Q930930.fallback
    · exact Q931770.fallback
    · exact Q924630.fallback
    · exact Q921060.fallback
    · exact Q925680.fallback
    · exact Q930930.fallback
    · exact Q922350.fallback
    · exact Q930930.fallback
    · exact Q921690.fallback
    · exact Q928200.fallback
    · exact Q933660.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N377
