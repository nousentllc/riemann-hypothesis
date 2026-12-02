import LowerUnified
import NumericFamily3_18
import RemainingLift3_18
namespace FM06.LowerSum3_382
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 382 = (219178878513031216879506569168098122805548855508642320714643454537906657125144174898978745721614531620930469116087810001122410726702534966893194243119801711160974203651569/50128301178026665179457223917504860224274138107697089723388132808960356561039466194532956051758545756432017905170109644649820023173471325985947475854507109120000000000000 : Rat) := by
  rw [ces_terms_cap 382 700 (by decide), primes_eq, entries_eq]
  exact s_0_383
end FM06.LowerSum3_382
namespace FM06.Lower.C3.N382
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 382 = base := by
  unfold coreData; simp only [show 382<NP by decide,ite_true,FM06.LowerSum3_382.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1004897≤q) (hi : q<1023698) :
    sumDiv q (wList anchor) 0 ≤ 996204351031 ∨ Ankeny.Checker.checkGen q 382=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=996204351031) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1021020.fallback
    · exact Q1021020.fallback
    · exact Q1009470.fallback
    · exact Q1009470.fallback
    · exact Q1011780.fallback
    · exact Q1007160.fallback
    · exact Q1021020.fallback
    · exact Q1015560.fallback
    · exact Q1010100.fallback
    · exact Q1007370.fallback
    · exact Q1012830.fallback
    · exact Q1017450.fallback
    · exact Q1006740.fallback
    · exact Q1009470.fallback
    · exact Q1012830.fallback
    · exact Q1011780.fallback
    · exact Q1007160.fallback
    · exact Q1021020.fallback
    · exact Q1009470.fallback
    · exact Q1011780.fallback
    · exact Q1007760.fallback
    · exact Q1015560.fallback
    · exact Q1010100.fallback
    · exact Q1012830.fallback
    · exact Q1006740.fallback
    · exact Q1021020.fallback
    · exact Q1009470.fallback
    · exact Q1015560.fallback
    · exact Q1010100.fallback
    · exact Q1007370.fallback
    · exact Q1012830.fallback
    · exact Q1017450.fallback
    · exact Q1006740.fallback
    · exact Q1009470.fallback
    · exact Q1009470.fallback
    · exact Q1007760.fallback
    · exact Q1021020.fallback
    · exact Q1009470.fallback
    · exact Q1009470.fallback
    · exact Q1017450.fallback
    · exact Q1021020.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N382
namespace FM06.LowerSum3_383
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 383 = (2624855133882963026158378874880102353999908526274479052450256027864404547933180447908668892011569276788238152373652275847198465934808996702175320992102529291634813950208861/599973104724506648866628648762636295809281090476499542626801714557244267589941111015816317744485094522295714302504749809402533402357484932894308851633631962280000000000000 : Rat) := by
  rw [ces_terms_cap 383 700 (by decide), primes_eq, entries_eq]
  exact s_0_384
end FM06.LowerSum3_383
namespace FM06.Lower.C3.N383
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 383 = base := by
  unfold coreData; simp only [show 383<NP by decide,ite_true,FM06.LowerSum3_383.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 1023698≤q) (hi : q<1042850) :
    sumDiv q (wList anchor) 0 ≤ 998299481262 ∨ Ankeny.Checker.checkGen q 383=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=998299481262) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1025640.fallback
    · exact Q1041810.fallback
    · exact Q1027950.fallback
    · exact Q1032570.fallback
    · exact Q1030260.fallback
    · exact Q1037400.fallback
    · exact Q1029210.fallback
    · exact Q1026480.fallback
    · exact Q1040130.fallback
    · exact Q1035300.fallback
    · exact Q1024590.fallback
    · exact Q1041390.fallback
    · exact Q1033410.fallback
    · exact Q1029420.fallback
    · exact Q1027950.fallback
    · exact Q1040130.fallback
    · exact Q1032570.fallback
    · exact Q1032240.fallback
    · exact Q1027950.fallback
    · exact Q1026480.fallback
    · exact Q1032240.fallback
    · exact Q1035300.fallback
    · exact Q1024590.fallback
    · exact Q1033410.fallback
    · exact Q1029420.fallback
    · exact Q1041810.fallback
    · exact Q1029210.fallback
    · exact Q1026480.fallback
    · exact Q1035300.fallback
    · exact Q1024590.fallback
    · exact Q1041390.fallback
    · exact Q1033410.fallback
    · exact Q1029420.fallback
    · exact Q1032240.fallback
    · exact Q1037400.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C3.N383
