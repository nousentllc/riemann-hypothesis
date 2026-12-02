import LowerUnified
import NumericFamily3_16
import RemainingLift3_16
namespace FM06.LowerSum3_378
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 378 = (1153843811921653575241062783833568305729412495197702266505440165777369328419028405724511964348973456243168309076111255054404876071908634423422672723797155896176259536097/264529293815444143427214901939339631790364844895499154213129988437785522749548634271941720589754858872992178919103480974405382708039426522353284833005314560000000000000 : Rat) := by
  rw [ces_terms_cap 378 700 (by decide), primes_eq, entries_eq]
  exact s_0_379
end FM06.LowerSum3_378
namespace FM06.Lower.C3.N378
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 378 = base := by
  unfold coreData; simp only [show 378<NP by decide,ite_true,FM06.LowerSum3_378.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 934910≤q) (hi : q<952400) :
    sumDiv q (wList anchor) 0 ≤ 987691125484 ∨ Ankeny.Checker.checkGen q 378=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=987691125484) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q942480.fallback
    · exact Q937860.fallback
    · exact Q940170.fallback
    · exact Q947100.fallback
    · exact Q951720.fallback
    · exact Q949410.fallback
    · exact Q941850.fallback
    · exact Q950040.fallback
    · exact Q939120.fallback
    · exact Q944580.fallback
    · exact Q949620.fallback
    · exact Q946050.fallback
    · exact Q937650.fallback
    · exact Q941640.fallback
    · exact Q943950.fallback
    · exact Q941640.fallback
    · exact Q951720.fallback
    · exact Q949410.fallback
    · exact Q948090.fallback
    · exact Q952380.fallback
    · exact Q947100.fallback
    · exact Q951720.fallback
    · exact Q939120.fallback
    · exact Q946050.fallback
    · exact Q937650.fallback
    · exact Q941640.fallback
    · exact Q943950.fallback
    · exact Q940170.fallback
    · exact Q947100.fallback
    · exact Q941850.fallback
    · exact Q950040.fallback
    · exact Q939120.fallback
    · exact Q946050.fallback
    · exact Q937650.fallback
    · exact Q943950.fallback
    · exact Q948090.fallback
    · exact Q952380.fallback
    · exact Q942480.fallback
    · exact Q949620.fallback
    · exact Q948090.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N378
namespace FM06.LowerSum3_379
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 379 = (27348032161987878918430628529143834321532794424424629622938858792525902205024728313458875273587187910656627368572412665034297777262470232850913584513593074754955951173993/6266037647253333147432152989688107528034267263462136215423516601120044570129933274316619506469818219554002238146263705581227502896683915748243434481813388640000000000000 : Rat) := by
  rw [ces_terms_cap 379 700 (by decide), primes_eq, entries_eq]
  exact s_0_380
end FM06.LowerSum3_379
namespace FM06.Lower.C3.N379
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 379 = base := by
  unfold coreData; simp only [show 379<NP by decide,ite_true,FM06.LowerSum3_379.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 952400≤q) (hi : q<970217) :
    sumDiv q (wList anchor) 0 ≤ 989715961172 ∨ Ankeny.Checker.checkGen q 379=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=989715961172) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q960960.fallback
    · exact Q965580.fallback
    · exact Q956340.fallback
    · exact Q954030.fallback
    · exact Q958650.fallback
    · exact Q963270.fallback
    · exact Q966420.fallback
    · exact Q969150.fallback
    · exact Q956760.fallback
    · exact Q956760.fallback
    · exact Q958650.fallback
    · exact Q963270.fallback
    · exact Q959310.fallback
    · exact Q954030.fallback
    · exact Q958650.fallback
    · exact Q966420.fallback
    · exact Q969150.fallback
    · exact Q956760.fallback
    · exact Q954030.fallback
    · exact Q966420.fallback
    · exact Q959310.fallback
    · exact Q960960.fallback
    · exact Q965580.fallback
    · exact Q956340.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N379
