import LowerUnified
import NumericFamily2_14
import RemainingLift2_14
namespace FM06.LowerSum2_339
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 339 = (251717246048580191735920412235796100789053719965617652046429702988517179446678433562309219258981310797324379700768420777194285779521714189353514333019/59170221787591344703030763614957469782895277619725180300824000084130301817054543124659879647694669782056228494458521763171294440276465120000000000000 : Rat) := by
  rw [ces_terms_cap 339 700 (by decide), primes_eq, entries_eq]
  exact s_0_340
end FM06.LowerSum2_339
namespace FM06.Lower.C2.N339
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 339 = base := by
  unfold coreData; simp only [show 339<NP by decide,ite_true,FM06.LowerSum2_339.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 451574≤q) (hi : q<460017) :
    sumDiv q (wList anchor) 0 ≤ 903930358272 ∨ Ankeny.Checker.checkGen q 339=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=903930358272) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q455070.fallback
    · exact Q459690.fallback
    · exact Q452760.fallback
    · exact Q455070.fallback
    · exact Q457380.fallback
    · exact Q459690.fallback
    · exact Q453180.fallback
    · exact Q455910.fallback
    · exact Q453180.fallback
    · exact Q455910.fallback
    · exact Q458640.fallback
    · exact Q453390.fallback
    · exact Q453390.fallback
    · exact Q456960.fallback
    · exact Q458850.fallback
    · exact Q454860.fallback
    · exact Q458850.fallback
    · exact Q454020.fallback
    · exact Q458430.fallback
    · exact Q456330.fallback
    · exact Q454020.fallback
    · exact Q456330.fallback
    · exact Q458430.fallback
    · exact Q453180.fallback
    · exact Q453390.fallback
    · exact Q455910.fallback
    · exact Q455070.fallback
    · exact Q459690.fallback
    · exact Q454740.fallback
    · exact Q459030.fallback
    · exact Q457710.fallback
    · exact Q454740.fallback
    · exact Q457710.fallback
    · exact Q459030.fallback
    · exact Q455070.fallback
    · exact Q459690.fallback
    · exact Q457470.fallback
    · exact Q459420.fallback
    · exact Q452010.fallback
    · exact Q457470.fallback
    · exact Q459420.fallback
    · exact Q454740.fallback
    · exact Q452010.fallback
    · exact Q453180.fallback
    · exact Q459030.fallback
    · exact Q455910.fallback
    · exact Q455430.fallback
    · exact Q457470.fallback
    · exact Q458490.fallback
    · exact Q458490.fallback
    · exact Q455430.fallback
    · exact Q453390.fallback
    · exact Q458850.fallback
    · exact Q459420.fallback
    · exact Q455430.fallback
    · exact Q452010.fallback
    · exact Q457710.fallback
    · exact Q454020.fallback
    · exact Q458490.fallback
    · exact Q458430.fallback
    · exact Q456330.fallback
    · exact Q456456.fallback
    · exact Q455532.fallback
    · exact Q456456.fallback
    · exact Q456918.fallback
    · exact Q455532.fallback
    · exact Q456918.fallback
    · exact Q456456.fallback
    · exact Q453180.fallback
    · exact Q455532.fallback
    · exact Q458850.fallback
    · exact Q456918.fallback
    · exact Q454020.fallback
    · exact Q458430.fallback
    · exact Q456330.fallback
    · exact Q456456.fallback
    · exact Q454740.fallback
    · exact Q455532.fallback
    · exact Q456918.fallback
    · exact Q457470.fallback
    · exact Q459420.fallback
    · exact Q452010.fallback
    · exact Q455430.fallback
    · exact Q458490.fallback
    · exact Q458850.fallback
    · exact Q456456.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N339
namespace FM06.LowerSum2_340
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 340 = (8060435452882443479101347006384625583994649883634510866489917988811622132124581612183074818989904897336121194202701579164611682193774926599722237609383/1893447097202923030496984435678639033052648883831205769626368002692169658145745379989116148726229433025799311822672696421481422088846883840000000000000 : Rat) := by
  rw [ces_terms_cap 340 700 (by decide), primes_eq, entries_eq]
  exact s_0_341
end FM06.LowerSum2_340
namespace FM06.Lower.C2.N340
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 340 = base := by
  unfold coreData; simp only [show 340<NP by decide,ite_true,FM06.LowerSum2_340.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 460017≤q) (hi : q<469075) :
    sumDiv q (wList anchor) 0 ≤ 906018436237 ∨ Ankeny.Checker.checkGen q 340=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=906018436237) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q468930.fallback
    · exact Q464310.fallback
    · exact Q466620.fallback
    · exact Q462000.fallback
    · exact Q464310.fallback
    · exact Q466620.fallback
    · exact Q468930.fallback
    · exact Q464100.fallback
    · exact Q466830.fallback
    · exact Q461370.fallback
    · exact Q464100.fallback
    · exact Q466830.fallback
    · exact Q460530.fallback
    · exact Q467670.fallback
    · exact Q460530.fallback
    · exact Q464100.fallback
    · exact Q467670.fallback
    · exact Q462840.fallback
    · exact Q468510.fallback
    · exact Q462210.fallback
    · exact Q460530.fallback
    · exact Q464310.fallback
    · exact Q462210.fallback
    · exact Q468510.fallback
    · exact Q466620.fallback
    · exact Q467670.fallback
    · exact Q467610.fallback
    · exact Q460020.fallback
    · exact Q465630.fallback
    · exact Q463980.fallback
    · exact Q462990.fallback
    · exact Q468930.fallback
    · exact Q463980.fallback
    · exact Q460020.fallback
    · exact Q462990.fallback
    · exact Q464310.fallback
    · exact Q465630.fallback
    · exact Q466620.fallback
    · exact Q467610.fallback
    · exact Q464100.fallback
    · exact Q466830.fallback
    · exact Q463710.fallback
    · exact Q463710.fallback
    · exact Q467610.fallback
    · exact Q460020.fallback
    · exact Q460530.fallback
    · exact Q465630.fallback
    · exact Q467670.fallback
    · exact Q462840.fallback
    · exact Q463980.fallback
    · exact Q462990.fallback
    · exact Q468510.fallback
    · exact Q463710.fallback
    · exact Q462210.fallback
    · exact Q463386.fallback
    · exact Q465234.fallback
    · exact Q468930.fallback
    · exact Q465234.fallback
    · exact Q463386.fallback
    · exact Q464310.fallback
    · exact Q466620.fallback
    · exact Q464100.fallback
    · exact Q466830.fallback
    · exact Q460530.fallback
    · exact Q463386.fallback
    · exact Q462840.fallback
    · exact Q465234.fallback
    · exact Q462210.fallback
    · exact Q460020.fallback
    · exact Q463386.fallback
    · exact Q463980.fallback
    · exact Q465234.fallback
    · exact Q462990.fallback
    · exact Q463710.fallback
    · exact Q468930.fallback
    · exact Q464100.fallback
    · exact Q466830.fallback
    · exact Q462840.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N340
