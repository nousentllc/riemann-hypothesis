import LowerUnified
import NumericFamily2_01
import RemainingLift2_01
namespace FM06.LowerSum2_313
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 313 = (3493021091549254431758559129172910052473864712093277253889280521722737882113758704647803182133783173011952711824451175638061676392395687372253/836673559418706569219294776834354580994621661646481708263868856289352133965662309475917956238201240065987780489390430282917543440000000000000 : Rat) := by
  rw [ces_terms_cap 313 700 (by decide), primes_eq, entries_eq]
  exact s_0_314
end FM06.LowerSum2_313
namespace FM06.Lower.C2.N313
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 313 = base := by
  unfold coreData; simp only [show 313<NP by decide,ite_true,FM06.LowerSum2_313.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 271240≤q) (hi : q<276576) :
    sumDiv q (wList anchor) 0 ≤ 847107262567 ∨ Ankeny.Checker.checkGen q 313=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=847107262567) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q274890.fallback
    · exact Q272580.fallback
    · exact Q272580.fallback
    · exact Q274890.fallback
    · exact Q275730.fallback
    · exact Q273000.fallback
    · exact Q275730.fallback
    · exact Q271320.fallback
    · exact Q271320.fallback
    · exact Q274890.fallback
    · exact Q275310.fallback
    · exact Q271320.fallback
    · exact Q275310.fallback
    · exact Q275310.fallback
    · exact Q274050.fallback
    · exact Q273420.fallback
    · exact Q271950.fallback
    · exact Q275520.fallback
    · exact Q276360.fallback
    · exact Q272580.fallback
    · exact Q275730.fallback
    · exact Q274560.fallback
    · exact Q274890.fallback
    · exact Q275880.fallback
    · exact Q273240.fallback
    · exact Q272580.fallback
    · exact Q271830.fallback
    · exact Q274170.fallback
    · exact Q274170.fallback
    · exact Q271830.fallback
    · exact Q275730.fallback
    · exact Q271320.fallback
    · exact Q271830.fallback
    · exact Q275310.fallback
    · exact Q274170.fallback
    · exact Q276276.fallback
    · exact Q274890.fallback
    · exact Q272118.fallback
    · exact Q276276.fallback
    · exact Q272118.fallback
    · exact Q272580.fallback
    · exact Q276276.fallback
    · exact Q275730.fallback
    · exact Q271320.fallback
    · exact Q275310.fallback
    · exact Q272118.fallback
    · exact Q276276.fallback
    · exact Q272118.fallback
    · exact Q271830.fallback
    · exact Q274170.fallback
    · exact Q274170.fallback
    · exact Q274890.fallback
    · exact Q272580.fallback
    · exact Q271320.fallback
    · exact Q275310.fallback
    · exact Q276276.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N313
namespace FM06.LowerSum2_314
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 314 = (111862873330474890861693755690289158272678187760504384825955977690065828671763531638807211804467510906874381005978088885455838426141878175272471/26773553901398610215017432858699346591827893172687414664443803401259268286901193903229374599622439682111608975660493769053361390080000000000000 : Rat) := by
  rw [ces_terms_cap 314 700 (by decide), primes_eq, entries_eq]
  exact s_0_315
end FM06.LowerSum2_314
namespace FM06.Lower.C2.N314
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 314 = base := by
  unfold coreData; simp only [show 314<NP by decide,ite_true,FM06.LowerSum2_314.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 276576≤q) (hi : q<282294) :
    sumDiv q (wList anchor) 0 ≤ 849266649118 ∨ Ankeny.Checker.checkGen q 314=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=849266649118) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q281820.fallback
    · exact Q277200.fallback
    · exact Q279510.fallback
    · exact Q281820.fallback
    · exact Q278460.fallback
    · exact Q281190.fallback
    · exact Q278460.fallback
    · exact Q281190.fallback
    · exact Q282030.fallback
    · exact Q278460.fallback
    · exact Q282030.fallback
    · exact Q279300.fallback
    · exact Q280140.fallback
    · exact Q280140.fallback
    · exact Q279930.fallback
    · exact Q279720.fallback
    · exact Q279930.fallback
    · exact Q278250.fallback
    · exact Q281820.fallback
    · exact Q282030.fallback
    · exact Q281190.fallback
    · exact Q278850.fallback
    · exact Q280500.fallback
    · exact Q282150.fallback
    · exact Q280830.fallback
    · exact Q280830.fallback
    · exact Q281820.fallback
    · exact Q278460.fallback
    · exact Q278070.fallback
    · exact Q278070.fallback
    · exact Q281190.fallback
    · exact Q281010.fallback
    · exact Q281010.fallback
    · exact Q282030.fallback
    · exact Q281010.fallback
    · exact Q280140.fallback
    · exact Q278070.fallback
    · exact Q280830.fallback
    · exact Q279930.fallback
    · exact Q282282.fallback
    · exact Q282282.fallback
    · exact Q281820.fallback
    · exact Q278460.fallback
    · exact Q282282.fallback
    · exact Q281190.fallback
    · exact Q282030.fallback
    · exact Q280140.fallback
    · exact Q279930.fallback
    · exact Q277134.fallback
    · exact Q277134.fallback
    · exact Q282282.fallback
    · exact Q277134.fallback
    · exact Q280830.fallback
    · exact Q277134.fallback
    · exact Q278070.fallback
    · exact Q281010.fallback
    · exact Q280140.fallback
    · exact Q278070.fallback
    · exact Q280830.fallback
    · exact Q278460.fallback
    · exact Q280140.fallback
    · exact Q277134.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N314
