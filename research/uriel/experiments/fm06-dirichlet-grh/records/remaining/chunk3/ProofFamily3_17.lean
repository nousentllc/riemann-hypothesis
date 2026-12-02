import LowerUnified
import NumericFamily3_17
import RemainingLift3_17
namespace FM06.LowerSum3_380
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 380 = (437832980039074425630412001443757358311393909112302316748236911142732305251008819831972807938051681700731978184857287405608320384070154121686210837477530980662359708270163/100256602356053330358914447835009720448548276215394179446776265617920713122078932389065912103517091512864035810340219289299640046346942651971894951709014218240000000000000 : Rat) := by
  rw [ces_terms_cap 380 700 (by decide), primes_eq, entries_eq]
  exact s_0_381
end FM06.LowerSum3_380
namespace FM06.Lower.C3.N380
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 380 = base := by
  unfold coreData; simp only [show 380<NP by decide,ite_true,FM06.LowerSum3_380.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 970217≤q) (hi : q<987405) :
    sumDiv q (wList anchor) 0 ≤ 991912530712 ∨ Ankeny.Checker.checkGen q 380=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=991912530712) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q981750.fallback
    · exact Q977130.fallback
    · exact Q979440.fallback
    · exact Q986370.fallback
    · exact Q984060.fallback
    · exact Q974820.fallback
    · exact Q974610.fallback
    · exact Q985530.fallback
    · exact Q971880.fallback
    · exact Q985320.fallback
    · exact Q981540.fallback
    · exact Q973560.fallback
    · exact Q980490.fallback
    · exact Q979440.fallback
    · exact Q984060.fallback
    · exact Q971880.fallback
    · exact Q978120.fallback
    · exact Q986700.fallback
    · exact Q977130.fallback
    · exact Q979440.fallback
    · exact Q986370.fallback
    · exact Q984060.fallback
    · exact Q981540.fallback
    · exact Q973560.fallback
    · exact Q980490.fallback
    · exact Q977130.fallback
    · exact Q979440.fallback
    · exact Q986370.fallback
    · exact Q984060.fallback
    · exact Q985320.fallback
    · exact Q981540.fallback
    · exact Q980490.fallback
    · exact Q978120.fallback
    · exact Q986700.fallback
    · exact Q981750.fallback
    · exact Q974610.fallback
    · exact Q985530.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N380
namespace FM06.LowerSum3_381
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 381 = (54762007152034798463828671160278012136116963758411681986600660351246548890911007407967425975684570407590063995232423893534889032340451981782670688973915728342959478466611/12532075294506666294864305979376215056068534526924272430847033202240089140259866548633239012939636439108004476292527411162455005793367831496486868963626777280000000000000 : Rat) := by
  rw [ces_terms_cap 381 700 (by decide), primes_eq, entries_eq]
  exact s_0_382
end FM06.LowerSum3_381
namespace FM06.Lower.C3.N381
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 381 = base := by
  unfold coreData; simp only [show 381<NP by decide,ite_true,FM06.LowerSum3_381.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 987405≤q) (hi : q<1004897) :
    sumDiv q (wList anchor) 0 ≤ 994103459644 ∨ Ankeny.Checker.checkGen q 381=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=994103459644) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q990990.fallback
    · exact Q1004850.fallback
    · exact Q1002540.fallback
    · exact Q993300.fallback
    · exact Q988680.fallback
    · exact Q1004640.fallback
    · exact Q999180.fallback
    · exact Q996450.fallback
    · exact Q996030.fallback
    · exact Q989520.fallback
    · exact Q990150.fallback
    · exact Q999180.fallback
    · exact Q996450.fallback
    · exact Q988680.fallback
    · exact Q995280.fallback
    · exact Q993300.fallback
    · exact Q995280.fallback
    · exact Q999180.fallback
    · exact Q996450.fallback
    · exact Q996030.fallback
    · exact Q989520.fallback
    · exact Q990150.fallback
    · exact Q993300.fallback
    · exact Q999180.fallback
    · exact Q996030.fallback
    · exact Q989520.fallback
    · exact Q990150.fallback
    · exact Q995280.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N381
