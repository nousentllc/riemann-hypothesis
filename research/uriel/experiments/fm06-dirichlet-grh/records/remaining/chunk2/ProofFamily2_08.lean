import LowerUnified
import NumericFamily2_08
import RemainingLift2_08
namespace FM06.LowerSum2_327
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 327 = (4475657609035357240591346728950911076019427323161903776213201446996412206080789226263837268784240474803897945789383141250518830101696504104604429/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 327 700 (by decide), primes_eq, entries_eq]
  exact s_0_328
end FM06.LowerSum2_327
namespace FM06.Lower.C2.N327
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 327 = base := by
  unfold coreData; simp only [show 327<NP by decide,ite_true,FM06.LowerSum2_327.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 357719≤q) (hi : q<364762) :
    sumDiv q (wList anchor) 0 ≤ 877802302232 ∨ Ankeny.Checker.checkGen q 327=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=877802302232) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q360360.fallback
    · exact Q358050.fallback
    · exact Q362670.fallback
    · exact Q358050.fallback
    · exact Q360360.fallback
    · exact Q362670.fallback
    · exact Q363090.fallback
    · exact Q360360.fallback
    · exact Q363090.fallback
    · exact Q360570.fallback
    · exact Q360570.fallback
    · exact Q364140.fallback
    · exact Q359100.fallback
    · exact Q363090.fallback
    · exact Q362250.fallback
    · exact Q359310.fallback
    · exact Q359310.fallback
    · exact Q360570.fallback
    · exact Q362670.fallback
    · exact Q364650.fallback
    · exact Q360360.fallback
    · exact Q364650.fallback
    · exact Q363660.fallback
    · exact Q363660.fallback
    · exact Q358050.fallback
    · exact Q362670.fallback
    · exact Q363090.fallback
    · exact Q358530.fallback
    · exact Q363630.fallback
    · exact Q363630.fallback
    · exact Q358530.fallback
    · exact Q360570.fallback
    · exact Q363660.fallback
    · exact Q358530.fallback
    · exact Q363630.fallback
    · exact Q359310.fallback
    · exact Q360360.fallback
    · exact Q361284.fallback
    · exact Q359898.fallback
    · exact Q361284.fallback
    · exact Q358050.fallback
    · exact Q359898.fallback
    · exact Q362670.fallback
    · exact Q363090.fallback
    · exact Q364182.fallback
    · exact Q364182.fallback
    · exact Q361284.fallback
    · exact Q360570.fallback
    · exact Q359898.fallback
    · exact Q364182.fallback
    · exact Q359310.fallback
    · exact Q364650.fallback
    · exact Q361284.fallback
    · exact Q363660.fallback
    · exact Q359898.fallback
    · exact Q364182.fallback
    · exact Q358530.fallback
    · exact Q363630.fallback
    · exact Q360360.fallback
    · exact Q358050.fallback
    · exact Q363090.fallback
    · exact Q364650.fallback
    · exact Q363660.fallback
    · exact Q360360.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N327
namespace FM06.LowerSum2_328
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 328 = (35830755184417263509252755125254657858944076394985633911057712641315682397371001634013518746181274731849798446236814864667497610646599756878717807/8487216586743359438160526216207692869609442135741910448628685678199188046947678467323711748080313379229380045284376524789915560655360000000000000 : Rat) := by
  rw [ces_terms_cap 328 700 (by decide), primes_eq, entries_eq]
  exact s_0_329
end FM06.LowerSum2_328
namespace FM06.Lower.C2.N328
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 328 = base := by
  unfold coreData; simp only [show 328<NP by decide,ite_true,FM06.LowerSum2_328.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 364762≤q) (hi : q<371943) :
    sumDiv q (wList anchor) 0 ≤ 880030580473 ∨ Ankeny.Checker.checkGen q 328=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=880030580473) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q371910.fallback
    · exact Q367290.fallback
    · exact Q364980.fallback
    · exact Q364980.fallback
    · exact Q367290.fallback
    · exact Q369600.fallback
    · exact Q371910.fallback
    · exact Q371280.fallback
    · exact Q365820.fallback
    · exact Q365820.fallback
    · exact Q368550.fallback
    · exact Q371280.fallback
    · exact Q367710.fallback
    · exact Q367710.fallback
    · exact Q371280.fallback
    · exact Q367080.fallback
    · exact Q371070.fallback
    · exact Q367080.fallback
    · exact Q371070.fallback
    · exact Q367080.fallback
    · exact Q371910.fallback
    · exact Q371490.fallback
    · exact Q371070.fallback
    · exact Q365190.fallback
    · exact Q370230.fallback
    · exact Q370230.fallback
    · exact Q365190.fallback
    · exact Q367290.fallback
    · exact Q371490.fallback
    · exact Q365820.fallback
    · exact Q364980.fallback
    · exact Q367710.fallback
    · exact Q368940.fallback
    · exact Q369930.fallback
    · exact Q371910.fallback
    · exact Q368940.fallback
    · exact Q367290.fallback
    · exact Q369930.fallback
    · exact Q364980.fallback
    · exact Q371280.fallback
    · exact Q367770.fallback
    · exact Q367770.fallback
    · exact Q368940.fallback
    · exact Q365820.fallback
    · exact Q367710.fallback
    · exact Q367080.fallback
    · exact Q371070.fallback
    · exact Q369930.fallback
    · exact Q367770.fallback
    · exact Q371490.fallback
    · exact Q365190.fallback
    · exact Q370230.fallback
    · exact Q366366.fallback
    · exact Q369138.fallback
    · exact Q371910.fallback
    · exact Q369138.fallback
    · exact Q367290.fallback
    · exact Q366366.fallback
    · exact Q364980.fallback
    · exact Q371280.fallback
    · exact Q366366.fallback
    · exact Q365820.fallback
    · exact Q369138.fallback
    · exact Q367710.fallback
    · exact Q367080.fallback
    · exact Q371070.fallback
    · exact Q371490.fallback
    · exact Q365190.fallback
    · exact Q370230.fallback
    · exact Q368940.fallback
    · exact Q366366.fallback
    · exact Q369138.fallback
    · exact Q369930.fallback
    · exact Q367770.fallback
    · exact Q371910.fallback
    · exact Q371280.fallback
    · exact Q367080.fallback
    · exact Q371070.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N328
