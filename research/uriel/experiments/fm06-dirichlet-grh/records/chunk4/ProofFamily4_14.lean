import LowerUnified
import NumericFamily4_14
import SeedProof4_08
namespace FM06.LowerSum4_412
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 412 = (8651525722240422289888574307526609511080347203489747651222121879388873791477662842600168924798480871536908430910340542032470382591897182596982751660478759756952212346585599039384524951/1945134070253206255045456635816205293759596585245593555121704564484423452456632326959525071278460291761502602103620011126269633979504279762748048642332310443828810808980480000000000000 : Rat) := by
  rw [ces_terms_cap 412 700 (by decide), primes_eq, entries_eq]
  exact s_0_413
end FM06.LowerSum4_412
namespace FM06.Lower.C4.N412
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 412 = base := by
  unfold coreData; simp only [show 412<NP by decide,ite_true,FM06.LowerSum4_412.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1712961≤q) (hi : q<1743313) :
    sumDiv q (wList anchor) 0 ≤ 1059616216481 ∨ Ankeny.Checker.checkGen q 412=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1059616216481) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1741740.fallback
    · exact Q1727880.fallback
    · exact Q1741740.fallback
    · exact Q1718640.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1741740.fallback
    · exact Q1717170.fallback
    · exact Q1717170.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N412
namespace FM06.LowerSum4_413
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 413 = (1082026307464081096457207823201434370432896181376401893115722715338205453857735472510233264807333442751294855715513434061962167849109703337217747952290457238003156812303439610536176447/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 413 700 (by decide), primes_eq, entries_eq]
  exact s_0_414
end FM06.LowerSum4_413
namespace FM06.Lower.C4.N413
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 413 = base := by
  unfold coreData; simp only [show 413<NP by decide,ite_true,FM06.LowerSum4_413.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1743313≤q) (hi : q<1772474) :
    sumDiv q (wList anchor) 0 ≤ 1061850017015 ∨ Ankeny.Checker.checkGen q 413=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1061850017015) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1771770.fallback
    · exact Q1767150.fallback
    · exact Q1755600.fallback
    · exact Q1753290.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
    · exact Q1758120.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1771770.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
    · exact Q1763580.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N413
