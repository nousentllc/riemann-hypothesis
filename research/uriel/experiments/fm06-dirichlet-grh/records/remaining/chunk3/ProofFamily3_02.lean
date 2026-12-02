import LowerUnified
import NumericFamily3_02
import RemainingLift3_02
namespace FM06.LowerSum3_350
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 350 = (3439257901367908256915624694366586838070993270465604739169848962231215247525811862937421845194217667274607747758569710943618198192372215460874931237716793879/802557433343979557167967071398965779869212282225136793116717154805104377386484709634876765357173970597031809208813960441557326307289684607864320000000000000 : Rat) := by
  rw [ces_terms_cap 350 700 (by decide), primes_eq, entries_eq]
  exact s_0_351
end FM06.LowerSum3_350
namespace FM06.Lower.C3.N350
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 350 = base := by
  unfold coreData; simp only [show 350<NP by decide,ite_true,FM06.LowerSum3_350.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 556970≤q) (hi : q<567386) :
    sumDiv q (wList anchor) 0 ≤ 927545196516 ∨ Ankeny.Checker.checkGen q 350=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=927545196516) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q563640.fallback
    · exact Q559020.fallback
    · exact Q561330.fallback
    · exact Q563640.fallback
    · exact Q565950.fallback
    · exact Q565110.fallback
    · exact Q559650.fallback
    · exact Q562380.fallback
    · exact Q559650.fallback
    · exact Q562380.fallback
    · exact Q565110.fallback
    · exact Q564060.fallback
    · exact Q560490.fallback
    · exact Q562590.fallback
    · exact Q566580.fallback
    · exact Q560280.fallback
    · exact Q566370.fallback
    · exact Q559860.fallback
    · exact Q567210.fallback
    · exact Q559650.fallback
    · exact Q559860.fallback
    · exact Q562590.fallback
    · exact Q563640.fallback
    · exact Q566580.fallback
    · exact Q567210.fallback
    · exact Q564060.fallback
    · exact Q562380.fallback
    · exact Q560490.fallback
    · exact Q561990.fallback
    · exact Q566610.fallback
    · exact Q558030.fallback
    · exact Q561660.fallback
    · exact Q561660.fallback
    · exact Q563640.fallback
    · exact Q558030.fallback
    · exact Q566610.fallback
    · exact Q561990.fallback
    · exact Q565110.fallback
    · exact Q559650.fallback
    · exact Q562380.fallback
    · exact Q561990.fallback
    · exact Q562020.fallback
    · exact Q562020.fallback
    · exact Q564060.fallback
    · exact Q566610.fallback
    · exact Q562020.fallback
    · exact Q562590.fallback
    · exact Q566580.fallback
    · exact Q558030.fallback
    · exact Q560280.fallback
    · exact Q561660.fallback
    · exact Q566370.fallback
    · exact Q559860.fallback
    · exact Q567210.fallback
    · exact Q558558.fallback
    · exact Q564564.fallback
    · exact Q558558.fallback
    · exact Q564564.fallback
    · exact Q563640.fallback
    · exact Q565110.fallback
    · exact Q558558.fallback
    · exact Q559650.fallback
    · exact Q564564.fallback
    · exact Q562380.fallback
    · exact Q564060.fallback
    · exact Q562590.fallback
    · exact Q566580.fallback
    · exact Q560280.fallback
    · exact Q566370.fallback
    · exact Q559860.fallback
    · exact Q558558.fallback
    · exact Q564564.fallback
    · exact Q561660.fallback
    · exact Q562020.fallback
    · exact Q565110.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N350
namespace FM06.LowerSum3_351
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 351 = (860381935271348735921553780024122491523638349317813520465745172120875865075835451416178254892210934340451973489946909723576035190638113640589052028380805171/200639358335994889291991767849741444967303070556284198279179288701276094346621177408719191339293492649257952302203490110389331576822421151966080000000000000 : Rat) := by
  rw [ces_terms_cap 351 700 (by decide), primes_eq, entries_eq]
  exact s_0_352
end FM06.LowerSum3_351
namespace FM06.Lower.C3.N351
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 351 = base := by
  unfold coreData; simp only [show 351<NP by decide,ite_true,FM06.LowerSum3_351.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 567386≤q) (hi : q<577997) :
    sumDiv q (wList anchor) 0 ≤ 929697429024 ∨ Ankeny.Checker.checkGen q 351=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=929697429024) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q570570.fallback
    · exact Q570570.fallback
    · exact Q572880.fallback
    · exact Q568260.fallback
    · exact Q575190.fallback
    · exact Q568260.fallback
    · exact Q570570.fallback
    · exact Q572880.fallback
    · exact Q575190.fallback
    · exact Q577500.fallback
    · exact Q570570.fallback
    · exact Q576030.fallback
    · exact Q567840.fallback
    · exact Q570570.fallback
    · exact Q573300.fallback
    · exact Q576030.fallback
    · exact Q574770.fallback
    · exact Q567630.fallback
    · exact Q569940.fallback
    · exact Q572460.fallback
    · exact Q572880.fallback
    · exact Q576870.fallback
    · exact Q572460.fallback
    · exact Q567630.fallback
    · exact Q569940.fallback
    · exact Q576870.fallback
    · exact Q575190.fallback
    · exact Q576030.fallback
    · exact Q570570.fallback
    · exact Q574860.fallback
    · exact Q577830.fallback
    · exact Q576840.fallback
    · exact Q572880.fallback
    · exact Q568260.fallback
    · exact Q574860.fallback
    · exact Q575190.fallback
    · exact Q577830.fallback
    · exact Q576810.fallback
    · exact Q570180.fallback
    · exact Q576810.fallback
    · exact Q570180.fallback
    · exact Q574860.fallback
    · exact Q574770.fallback
    · exact Q576810.fallback
    · exact Q570180.fallback
    · exact Q567630.fallback
    · exact Q577830.fallback
    · exact Q576840.fallback
    · exact Q569940.fallback
    · exact Q572460.fallback
    · exact Q576870.fallback
    · exact Q570570.fallback
    · exact Q570570.fallback
    · exact Q572880.fallback
    · exact Q568260.fallback
    · exact Q575190.fallback
    · exact Q575484.fallback
    · exact Q570570.fallback
    · exact Q575484.fallback
    · exact Q574770.fallback
    · exact Q575484.fallback
    · exact Q567630.fallback
    · exact Q569940.fallback
    · exact Q572460.fallback
    · exact Q570570.fallback
    · exact Q574860.fallback
    · exact Q576840.fallback
    · exact Q576810.fallback
    · exact Q575484.fallback
    · exact Q570180.fallback
    · exact Q570570.fallback
    · exact Q570570.fallback
    · exact Q572880.fallback
    · exact Q570570.fallback
    · exact Q574770.fallback
    · exact Q570570.fallback
    · exact Q570570.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N351
