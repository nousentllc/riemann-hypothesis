import LowerUnified
import NumericFamily4_16
import SeedProof4_08
import SeedProof4_09
namespace FM06.LowerSum4_416
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 416 = (69361036283771804239926552833216678537420130568407679278977860826636062921489244831566039166207623503490269087135473742514588796350940800284597613175364149958784345596585720772439136233/15561072562025650040363653086529642350076772681964748440973636515875387619653058615676200570227682334092020816828960089010157071836034238101984389138658483550630486471843840000000000000 : Rat) := by
  rw [ces_terms_cap 416 700 (by decide), primes_eq, entries_eq]
  exact s_0_417
end FM06.LowerSum4_416
namespace FM06.Lower.C4.N416
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 416 = base := by
  unfold coreData; simp only [show 416<NP by decide,ite_true,FM06.LowerSum4_416.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1835847≤q) (hi : q<1868378) :
    sumDiv q (wList anchor) 0 ≤ 1068033329105 ∨ Ankeny.Checker.checkGen q 416=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1068033329105) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1843380.fallback
    · exact Q1859550.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1856400.fallback
    · exact Q1867320.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
    · exact Q1861860.fallback
    · exact Q1845690.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N416
namespace FM06.LowerSum4_417
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 417 = (1084340590244125833254407308298514186238319162166383436767890407720110938061930947621095667430830934639857890371714843355546709339282296825842212660482421310657945021606641231760173197/243141758781650781880682079477025661719949573155699194390213070560552931557079040869940633909807536470187825262952501390783704247438034970343506080291538805478601351122560000000000000 : Rat) := by
  rw [ces_terms_cap 417 700 (by decide), primes_eq, entries_eq]
  exact s_0_418
end FM06.LowerSum4_417
namespace FM06.Lower.C4.N417
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 417 = base := by
  unfold coreData; simp only [show 417<NP by decide,ite_true,FM06.LowerSum4_417.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1868378≤q) (hi : q<1901486) :
    sumDiv q (wList anchor) 0 ≤ 1070106613556 ∨ Ankeny.Checker.checkGen q 417=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=1070106613556) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1891890.fallback
    · exact Q1884960.fallback
    · exact Q1887270.fallback
    · exact Q1875720.fallback
    · exact Q1887270.fallback
    · exact Q1883700.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1887270.fallback
    · exact Q1874730.fallback
    · exact Q1874730.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C4.N417
