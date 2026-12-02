import LowerUnified
import NumericFamily3_11
import RemainingLift3_11
namespace FM06.LowerSum3_368
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 368 = (24596014782093741168468099000956126073913955766839284369157989423909129817640584127949645373677036707989162268371287681294384820267092382016815931916265267393995974737/5673550537596657231682893339181547062527932330198373280710562754697812820365654354357999369217262388696883193975409779611911693470014509862805036632821760000000000000 : Rat) := by
  rw [ces_terms_cap 368 700 (by decide), primes_eq, entries_eq]
  exact s_0_369
end FM06.LowerSum3_368
namespace FM06.Lower.C3.N368
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 368 = base := by
  unfold coreData; simp only [show 368<NP by decide,ite_true,FM06.LowerSum3_368.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 779017≤q) (hi : q<793588) :
    sumDiv q (wList anchor) 0 ≤ 966210975437 ∨ Ankeny.Checker.checkGen q 368=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=966210975437) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q780780.fallback
    · exact Q785400.fallback
    · exact Q790020.fallback
    · exact Q787710.fallback
    · exact Q783090.fallback
    · exact Q788970.fallback
    · exact Q791700.fallback
    · exact Q783510.fallback
    · exact Q792540.fallback
    · exact Q781830.fallback
    · exact Q792120.fallback
    · exact Q785610.fallback
    · exact Q785610.fallback
    · exact Q781830.fallback
    · exact Q783090.fallback
    · exact Q789360.fallback
    · exact Q785070.fallback
    · exact Q791010.fallback
    · exact Q787710.fallback
    · exact Q791010.fallback
    · exact Q785070.fallback
    · exact Q783090.fallback
    · exact Q783510.fallback
    · exact Q785070.fallback
    · exact Q792540.fallback
    · exact Q791010.fallback
    · exact Q781830.fallback
    · exact Q792120.fallback
    · exact Q785610.fallback
    · exact Q787710.fallback
    · exact Q791700.fallback
    · exact Q783510.fallback
    · exact Q792540.fallback
    · exact Q792120.fallback
    · exact Q785610.fallback
    · exact Q789360.fallback
    · exact Q791010.fallback
    · exact Q785400.fallback
    · exact Q790020.fallback
    · exact Q788970.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N368
namespace FM06.LowerSum3_369
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 369 = (769106010376547599499619536184545949263841335303781735806244223109604560582069766478462613447946100703185814970424206210264193398091446561181821027689364569089711441/177298454299895538490090416849423345703997885318699165022205086084306650636426698573687480288039449646777599811731555612872240420937953433212657394775680000000000000 : Rat) := by
  rw [ces_terms_cap 369 700 (by decide), primes_eq, entries_eq]
  exact s_0_370
end FM06.LowerSum3_369
namespace FM06.Lower.C3.N369
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 369 = base := by
  unfold coreData; simp only [show 369<NP by decide,ite_true,FM06.LowerSum3_369.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 793588≤q) (hi : q<807645) :
    sumDiv q (wList anchor) 0 ≤ 968452610886 ∨ Ankeny.Checker.checkGen q 369=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=968452610886) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q796950.fallback
    · exact Q803880.fallback
    · exact Q794640.fallback
    · exact Q799260.fallback
    · exact Q801570.fallback
    · exact Q806190.fallback
    · exact Q805350.fallback
    · exact Q797160.fallback
    · exact Q794430.fallback
    · exact Q799890.fallback
    · exact Q806820.fallback
    · exact Q801990.fallback
    · exact Q805980.fallback
    · exact Q801780.fallback
    · exact Q800730.fallback
    · exact Q800730.fallback
    · exact Q805350.fallback
    · exact Q801990.fallback
    · exact Q797160.fallback
    · exact Q801780.fallback
    · exact Q794430.fallback
    · exact Q805980.fallback
    · exact Q806820.fallback
    · exact Q799260.fallback
    · exact Q802230.fallback
    · exact Q797940.fallback
    · exact Q793650.fallback
    · exact Q806520.fallback
    · exact Q797940.fallback
    · exact Q794640.fallback
    · exact Q806520.fallback
    · exact Q797940.fallback
    · exact Q793650.fallback
    · exact Q806520.fallback
    · exact Q805350.fallback
    · exact Q797160.fallback
    · exact Q794430.fallback
    · exact Q801990.fallback
    · exact Q800730.fallback
    · exact Q798798.fallback
    · exact Q803880.fallback
    · exact Q794640.fallback
    · exact Q798798.fallback
    · exact Q805350.fallback
    · exact Q797160.fallback
    · exact Q800730.fallback
    · exact Q802230.fallback
    · exact Q798798.fallback
    · exact Q797940.fallback
    · exact Q793650.fallback
    · exact Q806520.fallback
    · exact Q796950.fallback
    · exact Q802230.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N369
