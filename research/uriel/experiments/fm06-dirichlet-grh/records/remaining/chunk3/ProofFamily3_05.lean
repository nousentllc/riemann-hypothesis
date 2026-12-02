import LowerUnified
import NumericFamily3_05
import RemainingLift3_05
namespace FM06.LowerSum3_356
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 356 = (2437675422062847957637814260286913571145931068837806068166807639666254612152318543525345956774175999489169895409820509701180209640033413685543866819447946910029/566605547940849567360584752407669840587663871250946575940402311292403690434858205002222996342164823241504457301422656071739472372946517333152209920000000000000 : Rat) := by
  rw [ces_terms_cap 356 700 (by decide), primes_eq, entries_eq]
  exact s_0_357
end FM06.LowerSum3_356
namespace FM06.Lower.C3.N356
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 356 = base := by
  unfold coreData; simp only [show 356<NP by decide,ite_true,FM06.LowerSum3_356.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 623073≤q) (hi : q<634728) :
    sumDiv q (wList anchor) 0 ≤ 940527315862 ∨ Ankeny.Checker.checkGen q 356=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=940527315862) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q630630.fallback
    · exact Q628320.fallback
    · exact Q632940.fallback
    · exact Q626010.fallback
    · exact Q623700.fallback
    · exact Q626010.fallback
    · exact Q628320.fallback
    · exact Q630630.fallback
    · exact Q632940.fallback
    · exact Q627900.fallback
    · exact Q633360.fallback
    · exact Q625170.fallback
    · exact Q631890.fallback
    · exact Q634410.fallback
    · exact Q630420.fallback
    · exact Q626430.fallback
    · exact Q632730.fallback
    · exact Q627270.fallback
    · exact Q631470.fallback
    · exact Q628530.fallback
    · exact Q631890.fallback
    · exact Q628530.fallback
    · exact Q630420.fallback
    · exact Q631470.fallback
    · exact Q627270.fallback
    · exact Q632730.fallback
    · exact Q632940.fallback
    · exact Q626430.fallback
    · exact Q625170.fallback
    · exact Q626010.fallback
    · exact Q626340.fallback
    · exact Q626340.fallback
    · exact Q632940.fallback
    · exact Q629850.fallback
    · exact Q623220.fallback
    · exact Q629850.fallback
    · exact Q627900.fallback
    · exact Q633360.fallback
    · exact Q623220.fallback
    · exact Q626340.fallback
    · exact Q629850.fallback
    · exact Q623220.fallback
    · exact Q631890.fallback
    · exact Q634410.fallback
    · exact Q630420.fallback
    · exact Q628530.fallback
    · exact Q628320.fallback
    · exact Q627900.fallback
    · exact Q633360.fallback
    · exact Q631890.fallback
    · exact Q634410.fallback
    · exact Q629850.fallback
    · exact Q623220.fallback
    · exact Q630630.fallback
    · exact Q628320.fallback
    · exact Q627900.fallback
    · exact Q633360.fallback
    · exact Q629850.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N356
namespace FM06.LowerSum3_357
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 357 = (76226581047248296393517464940844997755380777859376066063750585275104574217447714465456258600594605535062108400270545927617032456718683161272792070647593086497/17706423373151548980018273512739682518364495976592080498137572227887615326089318906319468635692650726297014290669458002241858511654578666661006560000000000000 : Rat) := by
  rw [ces_terms_cap 357 700 (by decide), primes_eq, entries_eq]
  exact s_0_358
end FM06.LowerSum3_357
namespace FM06.Lower.C3.N357
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 357 = base := by
  unfold coreData; simp only [show 357<NP by decide,ite_true,FM06.LowerSum3_357.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 634728≤q) (hi : q<647230) :
    sumDiv q (wList anchor) 0 ≤ 942569440471 ∨ Ankeny.Checker.checkGen q 357=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=942569440471) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q637560.fallback
    · exact Q644490.fallback
    · exact Q642180.fallback
    · exact Q639870.fallback
    · exact Q635250.fallback
    · exact Q637560.fallback
    · exact Q639870.fallback
    · exact Q642180.fallback
    · exact Q644490.fallback
    · exact Q646800.fallback
    · exact Q641550.fallback
    · exact Q644280.fallback
    · exact Q647010.fallback
    · exact Q636090.fallback
    · exact Q635460.fallback
    · exact Q639030.fallback
    · exact Q646170.fallback
    · exact Q642390.fallback
    · exact Q647220.fallback
    · exact Q645540.fallback
    · exact Q637140.fallback
    · exact Q644910.fallback
    · exact Q641550.fallback
    · exact Q645540.fallback
    · exact Q644280.fallback
    · exact Q647220.fallback
    · exact Q647010.fallback
    · exact Q644910.fallback
    · exact Q635460.fallback
    · exact Q642180.fallback
    · exact Q639030.fallback
    · exact Q646170.fallback
    · exact Q636090.fallback
    · exact Q639870.fallback
    · exact Q634920.fallback
    · exact Q639210.fallback
    · exact Q639540.fallback
    · exact Q645150.fallback
    · exact Q644490.fallback
    · exact Q642180.fallback
    · exact Q639210.fallback
    · exact Q644670.fallback
    · exact Q637260.fallback
    · exact Q644670.fallback
    · exact Q634920.fallback
    · exact Q637260.fallback
    · exact Q641550.fallback
    · exact Q644280.fallback
    · exact Q647010.fallback
    · exact Q639540.fallback
    · exact Q645150.fallback
    · exact Q635460.fallback
    · exact Q642390.fallback
    · exact Q644670.fallback
    · exact Q637260.fallback
    · exact Q647220.fallback
    · exact Q645540.fallback
    · exact Q637140.fallback
    · exact Q636636.fallback
    · exact Q637560.fallback
    · exact Q644490.fallback
    · exact Q636636.fallback
    · exact Q640458.fallback
    · exact Q640458.fallback
    · exact Q641550.fallback
    · exact Q636636.fallback
    · exact Q644280.fallback
    · exact Q647010.fallback
    · exact Q640458.fallback
    · exact Q642390.fallback
    · exact Q647220.fallback
    · exact Q645540.fallback
    · exact Q637140.fallback
    · exact Q634920.fallback
    · exact Q636636.fallback
    · exact Q639540.fallback
    · exact Q645150.fallback
    · exact Q640458.fallback
    · exact Q644670.fallback
    · exact Q637260.fallback
    · exact Q637560.fallback
    · exact Q644490.fallback
    · exact Q642390.fallback
    · exact Q639540.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N357
