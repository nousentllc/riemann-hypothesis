import LowerUnified
import NumericFamily4_19
import SeedProof4_10
namespace FM06.LowerSum4_422
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 422 = (383563722152092701869318245718426055420180317355650893620462865024638682000786292656808018249213101800737854897747656619166853943900398840200576225046086851811836038575197489551931200595331/85779926214648832545940876275335699403474769510184364382478390867621953147474371460833315762112279251609324377119116585665709291087643861467248258114694307495239599473336922880000000000000 : Rat) := by
  rw [ces_terms_cap 422 700 (by decide), primes_eq, entries_eq]
  exact s_0_423
end FM06.LowerSum4_422
namespace FM06.Lower.C4.N422
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 422 = base := by
  unfold coreData; simp only [show 422<NP by decide,ite_true,FM06.LowerSum4_422.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2035911≤q) (hi : q<2071987) :
    sumDiv q (wList anchor) 0 ≤ 1080589366385 ∨ Ankeny.Checker.checkGen q 422=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1080589366385) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2042040.fallback
    · exact Q2042040.fallback
    · exact Q2062830.fallback
    · exact Q2062830.fallback
    · exact Q2042040.fallback
    · exact Q2062830.fallback
    · exact Q2042040.fallback
    · exact Q2062830.fallback
    · exact Q2042040.fallback
    · exact Q2062830.fallback
    · exact Q2042040.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N422
namespace FM06.LowerSum4_423
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 423 = (2254627944158075340875023541183801876094406735476933767322489676646508900227155349030053728376247909804628780964182546180078750822149916533734389792824307192139451265993090139375644195279929/503957066511061891207402648117597233995414270872333140747060546347278974741411932332395730102409640603204780715574809940786042085139907686120083516423829056534532646905854421920000000000000 : Rat) := by
  rw [ces_terms_cap 423 700 (by decide), primes_eq, entries_eq]
  exact s_0_424
end FM06.LowerSum4_423
namespace FM06.Lower.C4.N423
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 423 = base := by
  unfold coreData; simp only [show 423<NP by decide,ite_true,FM06.LowerSum4_423.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 2071987≤q) (hi : q<2097152) :
    sumDiv q (wList anchor) 0 ≤ 1083348982248 ∨ Ankeny.Checker.checkGen q 423=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1083348982248) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2072070.fallback
    · exact Q2081310.fallback
    · exact Q2072070.fallback
    · exact Q2076690.fallback
    · exact Q2076690.fallback
    · exact Q2081310.fallback
    · exact Q2088450.fallback
    · exact Q2074800.fallback
    · exact Q2072070.fallback
    · exact Q2081310.fallback
    · exact Q2076690.fallback
    · exact Q2072070.fallback
    · exact Q2081310.fallback
    · exact Q2076690.fallback
    · exact Q2076690.fallback
    · exact Q2072070.fallback
    · exact Q2081310.fallback
    · exact Q2076690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N423
