import LowerUnified
import NumericFamily2_12
import RemainingLift2_12
namespace FM06.LowerSum2_335
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 335 = (744889224922496378386111880409616133521048167363089939090521594937306212350313548805889633975648724614094868786421554429239288510004630589030250437/175579293138253248376945886097796646240045334183160772406005934967745702721230098292759286788411483032807799686820539356591378161057760000000000000 : Rat) := by
  rw [ces_terms_cap 335 700 (by decide), primes_eq, entries_eq]
  exact s_0_336
end FM06.LowerSum2_335
namespace FM06.Lower.C2.N335
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 335 = base := by
  unfold coreData; simp only [show 335<NP by decide,ite_true,FM06.LowerSum2_335.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 417692≤q) (hi : q<425916) :
    sumDiv q (wList anchor) 0 ≤ 895199724648 ∨ Ankeny.Checker.checkGen q 335=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=895199724648) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q420420.fallback
    · exact Q425040.fallback
    · exact Q422730.fallback
    · exact Q418110.fallback
    · exact Q418110.fallback
    · exact Q420420.fallback
    · exact Q422730.fallback
    · exact Q425040.fallback
    · exact Q423150.fallback
    · exact Q420420.fallback
    · exact Q423150.fallback
    · exact Q425880.fallback
    · exact Q421260.fallback
    · exact Q421260.fallback
    · exact Q424830.fallback
    · exact Q422940.fallback
    · exact Q418950.fallback
    · exact Q422940.fallback
    · exact Q420210.fallback
    · exact Q420210.fallback
    · exact Q423150.fallback
    · exact Q424410.fallback
    · exact Q424410.fallback
    · exact Q422940.fallback
    · exact Q421260.fallback
    · exact Q422730.fallback
    · exact Q418110.fallback
    · exact Q420090.fallback
    · exact Q425040.fallback
    · exact Q419430.fallback
    · exact Q419430.fallback
    · exact Q422730.fallback
    · exact Q420090.fallback
    · exact Q418110.fallback
    · exact Q421590.fallback
    · exact Q418470.fallback
    · exact Q423150.fallback
    · exact Q418470.fallback
    · exact Q421590.fallback
    · exact Q421260.fallback
    · exact Q422940.fallback
    · exact Q420090.fallback
    · exact Q420210.fallback
    · exact Q421590.fallback
    · exact Q418470.fallback
    · exact Q419430.fallback
    · exact Q424410.fallback
    · exact Q420420.fallback
    · exact Q425040.fallback
    · exact Q422730.fallback
    · exact Q425334.fallback
    · exact Q423150.fallback
    · exact Q425334.fallback
    · exact Q420546.fallback
    · exact Q420546.fallback
    · exact Q421260.fallback
    · exact Q420546.fallback
    · exact Q425334.fallback
    · exact Q422940.fallback
    · exact Q420210.fallback
    · exact Q424410.fallback
    · exact Q420090.fallback
    · exact Q419430.fallback
    · exact Q425334.fallback
    · exact Q421590.fallback
    · exact Q418470.fallback
    · exact Q420546.fallback
    · exact Q420420.fallback
    · exact Q425040.fallback
    · exact Q423150.fallback
    · exact Q420210.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N335
namespace FM06.LowerSum2_336
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 336 = (95411306997473143819374048945584261261235018246294099133493110717830824379207718392776061218329448510834850354962349447758971240634641181674153822561/22474149521696415792249073420517970718725802775444578867968759675871449948317452581473188708916669828199398359913029037643696404615393280000000000000 : Rat) := by
  rw [ces_terms_cap 336 700 (by decide), primes_eq, entries_eq]
  exact s_0_337
end FM06.LowerSum2_336
namespace FM06.Lower.C2.N336
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 336 = base := by
  unfold coreData; simp only [show 336<NP by decide,ite_true,FM06.LowerSum2_336.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 425916≤q) (hi : q<434302) :
    sumDiv q (wList anchor) 0 ≤ 897414583759 ∨ Ankeny.Checker.checkGen q 336=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=897414583759) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q431970.fallback
    · exact Q429660.fallback
    · exact Q427350.fallback
    · exact Q434280.fallback
    · exact Q427350.fallback
    · exact Q429660.fallback
    · exact Q431970.fallback
    · exact Q434280.fallback
    · exact Q434070.fallback
    · exact Q431340.fallback
    · exact Q428610.fallback
    · exact Q428610.fallback
    · exact Q431340.fallback
    · exact Q434070.fallback
    · exact Q428400.fallback
    · exact Q431970.fallback
    · exact Q426930.fallback
    · exact Q426930.fallback
    · exact Q430920.fallback
    · exact Q429870.fallback
    · exact Q432390.fallback
    · exact Q429660.fallback
    · exact Q427350.fallback
    · exact Q434280.fallback
    · exact Q434070.fallback
    · exact Q432390.fallback
    · exact Q431340.fallback
    · exact Q429870.fallback
    · exact Q426930.fallback
    · exact Q428610.fallback
    · exact Q433290.fallback
    · exact Q426360.fallback
    · exact Q432630.fallback
    · exact Q432630.fallback
    · exact Q429660.fallback
    · exact Q427350.fallback
    · exact Q434280.fallback
    · exact Q433290.fallback
    · exact Q429780.fallback
    · exact Q429780.fallback
    · exact Q434070.fallback
    · exact Q431340.fallback
    · exact Q433290.fallback
    · exact Q428610.fallback
    · exact Q426360.fallback
    · exact Q434010.fallback
    · exact Q434010.fallback
    · exact Q432630.fallback
    · exact Q429780.fallback
    · exact Q426930.fallback
    · exact Q434010.fallback
    · exact Q429870.fallback
    · exact Q432390.fallback
    · exact Q426426.fallback
    · exact Q431970.fallback
    · exact Q429660.fallback
    · exact Q427350.fallback
    · exact Q434280.fallback
    · exact Q426426.fallback
    · exact Q426972.fallback
    · exact Q426972.fallback
    · exact Q434070.fallback
    · exact Q426426.fallback
    · exact Q431340.fallback
    · exact Q426972.fallback
    · exact Q426930.fallback
    · exact Q429870.fallback
    · exact Q432390.fallback
    · exact Q426426.fallback
    · exact Q426360.fallback
    · exact Q432630.fallback
    · exact Q426972.fallback
    · exact Q429780.fallback
    · exact Q434010.fallback
    · exact Q431970.fallback
    · exact Q429660.fallback
    · exact Q427350.fallback
    · exact Q426360.fallback
    · exact Q432630.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N336
