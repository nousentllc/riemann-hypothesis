import LowerUnified
import NumericFamily3_01
import RemainingLift3_01
namespace FM06.LowerSum3_348
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 348 = (2460399551267396652688152044120769291886430837946004411586249993513637015152702700081233288392011644608903176903905793599268184558889086938494545399048729/574897874888237505134646899282926776410610517353249851802805984817410012454501940999195390657001411602458316052158997450972296781726135105920000000000000 : Rat) := by
  rw [ces_terms_cap 348 700 (by decide), primes_eq, entries_eq]
  exact s_0_349
end FM06.LowerSum3_348
namespace FM06.Lower.C3.N348
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 348 = base := by
  unfold coreData; simp only [show 348<NP by decide,ite_true,FM06.LowerSum3_348.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 536185≤q) (hi : q<546212) :
    sumDiv q (wList anchor) 0 ≤ 923262536245 ∨ Ankeny.Checker.checkGen q 348=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=923262536245) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q540540.fallback
    · exact Q542850.fallback
    · exact Q545160.fallback
    · exact Q538230.fallback
    · exact Q538230.fallback
    · exact Q540540.fallback
    · exact Q542850.fallback
    · exact Q545160.fallback
    · exact Q537810.fallback
    · exact Q543270.fallback
    · exact Q537810.fallback
    · exact Q540540.fallback
    · exact Q543270.fallback
    · exact Q546000.fallback
    · exact Q542640.fallback
    · exact Q539070.fallback
    · exact Q545790.fallback
    · exact Q542010.fallback
    · exact Q540330.fallback
    · exact Q542850.fallback
    · exact Q545160.fallback
    · exact Q540330.fallback
    · exact Q542010.fallback
    · exact Q545790.fallback
    · exact Q539070.fallback
    · exact Q537810.fallback
    · exact Q543270.fallback
    · exact Q538230.fallback
    · exact Q544830.fallback
    · exact Q544170.fallback
    · exact Q545490.fallback
    · exact Q539220.fallback
    · exact Q538890.fallback
    · exact Q545490.fallback
    · exact Q542190.fallback
    · exact Q539220.fallback
    · exact Q542850.fallback
    · exact Q542190.fallback
    · exact Q545160.fallback
    · exact Q538890.fallback
    · exact Q544170.fallback
    · exact Q544830.fallback
    · exact Q543660.fallback
    · exact Q540930.fallback
    · exact Q543660.fallback
    · exact Q540930.fallback
    · exact Q544830.fallback
    · exact Q542640.fallback
    · exact Q543660.fallback
    · exact Q544170.fallback
    · exact Q545490.fallback
    · exact Q539220.fallback
    · exact Q540930.fallback
    · exact Q538890.fallback
    · exact Q542010.fallback
    · exact Q542190.fallback
    · exact Q540330.fallback
    · exact Q540540.fallback
    · exact Q541926.fallback
    · exact Q544236.fallback
    · exact Q541926.fallback
    · exact Q544236.fallback
    · exact Q542850.fallback
    · exact Q545160.fallback
    · exact Q538356.fallback
    · exact Q538356.fallback
    · exact Q542640.fallback
    · exact Q541926.fallback
    · exact Q538356.fallback
    · exact Q544236.fallback
    · exact Q541926.fallback
    · exact Q545490.fallback
    · exact Q544236.fallback
    · exact Q539220.fallback
    · exact Q538356.fallback
    · exact Q543660.fallback
    · exact Q540540.fallback
    · exact Q542640.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N348
namespace FM06.LowerSum3_349
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 349 = (214810940873309841441095232611522709267640946791495905208629665455612635870629536222758062637408348008279164156718004371173349807844670356594810676675341199/50159839583998722322997941962435361241825767639071049569794822175319023586655294352179797834823373162314488075550872527597332894205605287991520000000000000 : Rat) := by
  rw [ces_terms_cap 349 700 (by decide), primes_eq, entries_eq]
  exact s_0_350
end FM06.LowerSum3_349
namespace FM06.Lower.C3.N349
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 349 = base := by
  unfold coreData; simp only [show 349<NP by decide,ite_true,FM06.LowerSum3_349.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 546212≤q) (hi : q<556970) :
    sumDiv q (wList anchor) 0 ≤ 925335553192 ∨ Ankeny.Checker.checkGen q 349=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=925335553192) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q549780.fallback
    · exact Q547470.fallback
    · exact Q552090.fallback
    · exact Q556710.fallback
    · exact Q547470.fallback
    · exact Q549780.fallback
    · exact Q552090.fallback
    · exact Q554400.fallback
    · exact Q556710.fallback
    · exact Q556920.fallback
    · exact Q554190.fallback
    · exact Q548730.fallback
    · exact Q551460.fallback
    · exact Q548730.fallback
    · exact Q551460.fallback
    · exact Q554190.fallback
    · exact Q556920.fallback
    · exact Q553350.fallback
    · exact Q550620.fallback
    · exact Q546630.fallback
    · exact Q554610.fallback
    · exact Q551670.fallback
    · exact Q550830.fallback
    · exact Q550830.fallback
    · exact Q548730.fallback
    · exact Q551670.fallback
    · exact Q547470.fallback
    · exact Q551460.fallback
    · exact Q546630.fallback
    · exact Q554610.fallback
    · exact Q552090.fallback
    · exact Q556710.fallback
    · exact Q553410.fallback
    · exact Q554070.fallback
    · exact Q553410.fallback
    · exact Q554070.fallback
    · exact Q547470.fallback
    · exact Q550290.fallback
    · exact Q548340.fallback
    · exact Q556140.fallback
    · exact Q554190.fallback
    · exact Q556140.fallback
    · exact Q548340.fallback
    · exact Q553410.fallback
    · exact Q548730.fallback
    · exact Q550290.fallback
    · exact Q551460.fallback
    · exact Q553350.fallback
    · exact Q550290.fallback
    · exact Q550620.fallback
    · exact Q548340.fallback
    · exact Q556140.fallback
    · exact Q554070.fallback
    · exact Q551670.fallback
    · exact Q550830.fallback
    · exact Q552552.fallback
    · exact Q549780.fallback
    · exact Q552552.fallback
    · exact Q547470.fallback
    · exact Q552552.fallback
    · exact Q554190.fallback
    · exact Q548730.fallback
    · exact Q551460.fallback
    · exact Q553350.fallback
    · exact Q550620.fallback
    · exact Q552552.fallback
    · exact Q553410.fallback
    · exact Q548340.fallback
    · exact Q556140.fallback
    · exact Q549780.fallback
    · exact Q556920.fallback
    · exact Q554190.fallback
    · exact Q550620.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N349
