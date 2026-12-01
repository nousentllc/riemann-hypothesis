import LowerUnified
import NumericFamily4_15
import SeedProof4_08
namespace FM06.LowerSum4_414
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 414 = (4330436282801441910573836571273085991854438307605661446141523537012857049520675013522164029987784143269746537479531967347908463187264831427992735247123300010701145807859736886710905413/972567035126603127522728317908102646879798292622796777560852282242211726228316163479762535639230145880751301051810005563134816989752139881374024321166155221914405404490240000000000000 : Rat) := by
  rw [ces_terms_cap 414 700 (by decide), primes_eq, entries_eq]
  exact s_0_415
end FM06.LowerSum4_414
namespace FM06.Lower.C4.N414
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 414 = base := by
  unfold coreData; simp only [show 414<NP by decide,ite_true,FM06.LowerSum4_414.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1772474≤q) (hi : q<1803882) :
    sumDiv q (wList anchor) 0 ≤ 1063905084409 ∨ Ankeny.Checker.checkGen q 414=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1063905084409) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1801800.fallback
    · exact Q1799490.fallback
    · exact Q1790250.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
    · exact Q1799490.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N414
namespace FM06.LowerSum4_415
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 415 = (135398628179889452606011246768474820881048977941541547438102979134633300243233427003723378265675483674865288508360261738983938722313708622687821172246555500879467897212543667589673659/30392719847706347735085259934628207714993696644462399298776633820069116444634880108742579238725942058773478157869062673847963030929754371292938260036442350684825168890320000000000000 : Rat) := by
  rw [ces_terms_cap 415 700 (by decide), primes_eq, entries_eq]
  exact s_0_416
end FM06.LowerSum4_415
namespace FM06.Lower.C4.N415
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 415 = base := by
  unfold coreData; simp only [show 415<NP by decide,ite_true,FM06.LowerSum4_415.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1803882≤q) (hi : q<1835847) :
    sumDiv q (wList anchor) 0 ≤ 1065988627870 ∨ Ankeny.Checker.checkGen q 415=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1065988627870) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1806420.fallback
    · exact Q1808730.fallback
    · exact Q1831830.fallback
    · exact Q1809990.fallback
    · exact Q1815450.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
    · exact Q1831830.fallback
    · exact Q1806420.fallback
    · exact Q1820910.fallback
    · exact Q1820910.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N415
