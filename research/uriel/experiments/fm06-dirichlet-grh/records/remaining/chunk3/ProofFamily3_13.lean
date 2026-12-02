import LowerUnified
import NumericFamily3_13
import RemainingLift3_13
namespace FM06.LowerSum3_372
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 372 = (6164257232979573904285785373664590786309641654890893146539050283546480703452361782966624775426036090586584185753477491649326304438027697736004692166846244707173181903/1418387634399164307920723334795386765631983082549593320177640688674453205091413588589499842304315597174220798493852444902977923367503627465701259158205440000000000000 : Rat) := by
  rw [ces_terms_cap 372 700 (by decide), primes_eq, entries_eq]
  exact s_0_373
end FM06.LowerSum3_372
namespace FM06.Lower.C3.N372
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 372 = base := by
  unfold coreData; simp only [show 372<NP by decide,ite_true,FM06.LowerSum3_372.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 838145≤q) (hi : q<853825) :
    sumDiv q (wList anchor) 0 ≤ 974808491074 ∨ Ankeny.Checker.checkGen q 372=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=974808491074) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q840840.fallback
    · exact Q850080.fallback
    · exact Q852390.fallback
    · exact Q845460.fallback
    · exact Q843150.fallback
    · exact Q847770.fallback
    · exact Q846300.fallback
    · exact Q843570.fallback
    · exact Q849030.fallback
    · exact Q838950.fallback
    · exact Q842520.fallback
    · exact Q846090.fallback
    · exact Q845880.fallback
    · exact Q849870.fallback
    · exact Q840420.fallback
    · exact Q839790.fallback
    · exact Q845880.fallback
    · exact Q842520.fallback
    · exact Q845460.fallback
    · exact Q849870.fallback
    · exact Q843150.fallback
    · exact Q846090.fallback
    · exact Q843570.fallback
    · exact Q852720.fallback
    · exact Q845460.fallback
    · exact Q843150.fallback
    · exact Q852150.fallback
    · exact Q846300.fallback
    · exact Q843570.fallback
    · exact Q838950.fallback
    · exact Q842520.fallback
    · exact Q846090.fallback
    · exact Q845880.fallback
    · exact Q849870.fallback
    · exact Q840420.fallback
    · exact Q839790.fallback
    · exact Q852390.fallback
    · exact Q845460.fallback
    · exact Q843150.fallback
    · exact Q846300.fallback
    · exact Q838950.fallback
    · exact Q842520.fallback
    · exact Q845880.fallback
    · exact Q840420.fallback
    · exact Q839790.fallback
    · exact Q852720.fallback
    · exact Q852150.fallback
    · exact Q850080.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N372
namespace FM06.LowerSum3_373
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 373 = (287583909168418227327265490216505476991745298360870221581253078137400442662451849267079834622316867229876364275353427118395735087192469332606926927938675329846702770743/66132323453861035856803725484834907947591211223874788553282497109446380687387158567985430147438714718248044729775870243601345677009856630588321208251328640000000000000 : Rat) := by
  rw [ces_terms_cap 373 700 (by decide), primes_eq, entries_eq]
  exact s_0_374
end FM06.LowerSum3_373
namespace FM06.Lower.C3.N373
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 373 = base := by
  unfold coreData; simp only [show 373<NP by decide,ite_true,FM06.LowerSum3_373.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 853825≤q) (hi : q<869797) :
    sumDiv q (wList anchor) 0 ≤ 976943063377 ∨ Ankeny.Checker.checkGen q 373=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=976943063377) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q863940.fallback
    · exact Q859320.fallback
    · exact Q854700.fallback
    · exact Q868560.fallback
    · exact Q857010.fallback
    · exact Q861630.fallback
    · exact Q868140.fallback
    · exact Q862680.fallback
    · exact Q857220.fallback
    · exact Q854490.fallback
    · exact Q865410.fallback
    · exact Q865830.fallback
    · exact Q857850.fallback
    · exact Q854910.fallback
    · exact Q858690.fallback
    · exact Q862680.fallback
    · exact Q857220.fallback
    · exact Q869550.fallback
    · exact Q865260.fallback
    · exact Q868560.fallback
    · exact Q857010.fallback
    · exact Q868140.fallback
    · exact Q862680.fallback
    · exact Q869550.fallback
    · exact Q865260.fallback
    · exact Q865830.fallback
    · exact Q857850.fallback
    · exact Q854910.fallback
    · exact Q858690.fallback
    · exact Q859320.fallback
    · exact Q854700.fallback
    · exact Q868560.fallback
    · exact Q857010.fallback
    · exact Q868140.fallback
    · exact Q865830.fallback
    · exact Q857850.fallback
    · exact Q858690.fallback
    · exact Q869550.fallback
    · exact Q865260.fallback
    · exact Q863940.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N373
