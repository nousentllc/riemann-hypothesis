import LowerUnified
import NumericFamily3_08
import RemainingLift3_08
namespace FM06.LowerSum3_362
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 362 = (8345785517072532167532510658437546902129208279663229990268353787403631140187178141665554305054218247498896817748605893040060754499354316340609418648452039794879467/1932408221252267449483274298086357991324227632901353297244742082662742786228083908160081529024953129665150951626501968532667470527934097364715611932160000000000000 : Rat) := by
  rw [ces_terms_cap 362 700 (by decide), primes_eq, entries_eq]
  exact s_0_363
end FM06.LowerSum3_362
namespace FM06.Lower.C3.N362
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 362 = base := by
  unfold coreData; simp only [show 362<NP by decide,ite_true,FM06.LowerSum3_362.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 697033≤q) (hi : q<710073) :
    sumDiv q (wList anchor) 0 ≤ 953380532532 ∨ Ankeny.Checker.checkGen q 362=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=953380532532) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q706860.fallback
    · exact Q702240.fallback
    · exact Q704550.fallback
    · exact Q699930.fallback
    · exact Q697620.fallback
    · exact Q709170.fallback
    · exact Q707070.fallback
    · exact Q704340.fallback
    · exact Q701610.fallback
    · exact Q703290.fallback
    · exact Q706230.fallback
    · exact Q700350.fallback
    · exact Q705180.fallback
    · exact Q704340.fallback
    · exact Q706230.fallback
    · exact Q704550.fallback
    · exact Q705180.fallback
    · exact Q699930.fallback
    · exact Q697620.fallback
    · exact Q703290.fallback
    · exact Q703560.fallback
    · exact Q705870.fallback
    · exact Q705870.fallback
    · exact Q703560.fallback
    · exact Q704550.fallback
    · exact Q699930.fallback
    · exact Q707070.fallback
    · exact Q703560.fallback
    · exact Q704340.fallback
    · exact Q706230.fallback
    · exact Q700350.fallback
    · exact Q705870.fallback
    · exact Q705180.fallback
    · exact Q702240.fallback
    · exact Q704550.fallback
    · exact Q699930.fallback
    · exact Q705432.fallback
    · exact Q705432.fallback
    · exact Q707070.fallback
    · exact Q704340.fallback
    · exact Q705432.fallback
    · exact Q706230.fallback
    · exact Q700350.fallback
    · exact Q703560.fallback
    · exact Q705870.fallback
    · exact Q705432.fallback
    · exact Q706860.fallback
    · exact Q702240.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N362
namespace FM06.LowerSum3_363
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 363 = (2870694433251515505005306826822630873910365301578290060905873818211105429876511138521023637346116844557620353962567855445726188961490792148513744075588665095732641/664265326055466935759875539967185559517703248809840195927880090915317832765903843430028025602327638322395639621610051683104442993977345969120991601680000000000000 : Rat) := by
  rw [ces_terms_cap 363 700 (by decide), primes_eq, entries_eq]
  exact s_0_364
end FM06.LowerSum3_363
namespace FM06.Lower.C3.N363
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 363 = base := by
  unfold coreData; simp only [show 363<NP by decide,ite_true,FM06.LowerSum3_363.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 710073≤q) (hi : q<723355) :
    sumDiv q (wList anchor) 0 ≤ 955565412773 ∨ Ankeny.Checker.checkGen q 363=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=955565412773) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q720720.fallback
    · exact Q716100.fallback
    · exact Q713790.fallback
    · exact Q718410.fallback
    · exact Q723030.fallback
    · exact Q712530.fallback
    · exact Q715260.fallback
    · exact Q717990.fallback
    · exact Q717570.fallback
    · exact Q721140.fallback
    · exact Q710430.fallback
    · exact Q710220.fallback
    · exact Q714210.fallback
    · exact Q722190.fallback
    · exact Q714840.fallback
    · exact Q718620.fallback
    · exact Q722610.fallback
    · exact Q718620.fallback
    · exact Q717570.fallback
    · exact Q710220.fallback
    · exact Q721140.fallback
    · exact Q713790.fallback
    · exact Q715260.fallback
    · exact Q714210.fallback
    · exact Q722190.fallback
    · exact Q710430.fallback
    · exact Q712140.fallback
    · exact Q721050.fallback
    · exact Q716100.fallback
    · exact Q712140.fallback
    · exact Q713790.fallback
    · exact Q712530.fallback
    · exact Q712140.fallback
    · exact Q717570.fallback
    · exact Q721140.fallback
    · exact Q721050.fallback
    · exact Q710220.fallback
    · exact Q714840.fallback
    · exact Q718620.fallback
    · exact Q722610.fallback
    · exact Q714714.fallback
    · exact Q722568.fallback
    · exact Q716100.fallback
    · exact Q714714.fallback
    · exact Q712530.fallback
    · exact Q722568.fallback
    · exact Q717570.fallback
    · exact Q714840.fallback
    · exact Q722610.fallback
    · exact Q714714.fallback
    · exact Q722568.fallback
    · exact Q721050.fallback
    · exact Q714714.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N363
