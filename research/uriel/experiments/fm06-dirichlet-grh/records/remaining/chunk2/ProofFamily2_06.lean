import LowerUnified
import NumericFamily2_06
import RemainingLift2_06
namespace FM06.LowerSum2_323
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 323 = (4462713128570829327707120932795590465711873512668943382957026293075424284127696956542281300583604087557294725024160365755816343870685523476527929/1060902073342919929770065777025961608701180266967738806078585709774898505868459808415463968510039172403672505660547065598739445081920000000000000 : Rat) := by
  rw [ces_terms_cap 323 700 (by decide), primes_eq, entries_eq]
  exact s_0_324
end FM06.LowerSum2_323
namespace FM06.Lower.C2.N323
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 323 = base := by
  unfold coreData; simp only [show 323<NP by decide,ite_true,FM06.LowerSum2_323.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 330890≤q) (hi : q<337403) :
    sumDiv q (wList anchor) 0 ≤ 869078680695 ∨ Ankeny.Checker.checkGen q 323=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=869078680695) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q334950.fallback
    · exact Q337260.fallback
    · exact Q332640.fallback
    · exact Q334950.fallback
    · exact Q337260.fallback
    · exact Q335790.fallback
    · exact Q333060.fallback
    · exact Q333060.fallback
    · exact Q335790.fallback
    · exact Q332010.fallback
    · exact Q335580.fallback
    · exact Q332010.fallback
    · exact Q335580.fallback
    · exact Q331170.fallback
    · exact Q331170.fallback
    · exact Q335160.fallback
    · exact Q333270.fallback
    · exact Q334950.fallback
    · exact Q332010.fallback
    · exact Q334110.fallback
    · exact Q335790.fallback
    · exact Q334110.fallback
    · exact Q335580.fallback
    · exact Q333060.fallback
    · exact Q337260.fallback
    · exact Q331170.fallback
    · exact Q334620.fallback
    · exact Q330990.fallback
    · exact Q332310.fallback
    · exact Q334950.fallback
    · exact Q332310.fallback
    · exact Q330990.fallback
    · exact Q337260.fallback
    · exact Q331890.fallback
    · exact Q331890.fallback
    · exact Q335790.fallback
    · exact Q333060.fallback
    · exact Q332010.fallback
    · exact Q335580.fallback
    · exact Q330990.fallback
    · exact Q332310.fallback
    · exact Q331170.fallback
    · exact Q331890.fallback
    · exact Q334110.fallback
    · exact Q334950.fallback
    · exact Q337260.fallback
    · exact Q335790.fallback
    · exact Q333060.fallback
    · exact Q332010.fallback
    · exact Q335580.fallback
    · exact Q331170.fallback
    · exact Q334110.fallback
    · exact Q335478.fallback
    · exact Q335478.fallback
    · exact Q335478.fallback
    · exact Q330990.fallback
    · exact Q332310.fallback
    · exact Q335478.fallback
    · exact Q331890.fallback
    · exact Q334950.fallback
    · exact Q335790.fallback
    · exact Q332010.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N323
namespace FM06.LowerSum2_324
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 324 = (17863916851048442704387563469894676182509747433488113187984800466536768279963445765054769651722095666987324743276357041994770662512188361391855591/4243608293371679719080263108103846434804721067870955224314342839099594023473839233661855874040156689614690022642188262394957780327680000000000000 : Rat) := by
  rw [ces_terms_cap 324 700 (by decide), primes_eq, entries_eq]
  exact s_0_325
end FM06.LowerSum2_324
namespace FM06.Lower.C2.N324
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 324 = base := by
  unfold coreData; simp only [show 324<NP by decide,ite_true,FM06.LowerSum2_324.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 337403≤q) (hi : q<344046) :
    sumDiv q (wList anchor) 0 ≤ 871255483195 ∨ Ankeny.Checker.checkGen q 324=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=871255483195) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q341880.fallback
    · exact Q339570.fallback
    · exact Q341880.fallback
    · exact Q338520.fallback
    · exact Q338520.fallback
    · exact Q341250.fallback
    · exact Q343980.fallback
    · exact Q339150.fallback
    · exact Q339150.fallback
    · exact Q342720.fallback
    · exact Q343140.fallback
    · exact Q339150.fallback
    · exact Q343140.fallback
    · exact Q342930.fallback
    · exact Q338100.fallback
    · exact Q342930.fallback
    · exact Q341040.fallback
    · exact Q338520.fallback
    · exact Q341880.fallback
    · exact Q343140.fallback
    · exact Q342930.fallback
    · exact Q338910.fallback
    · exact Q338910.fallback
    · exact Q343200.fallback
    · exact Q342210.fallback
    · exact Q341880.fallback
    · exact Q342210.fallback
    · exact Q338910.fallback
    · exact Q340860.fallback
    · exact Q340860.fallback
    · exact Q338520.fallback
    · exact Q338910.fallback
    · exact Q339150.fallback
    · exact Q340170.fallback
    · exact Q340170.fallback
    · exact Q342210.fallback
    · exact Q340860.fallback
    · exact Q343140.fallback
    · exact Q340170.fallback
    · exact Q342930.fallback
    · exact Q342342.fallback
    · exact Q337722.fallback
    · exact Q342342.fallback
    · exact Q341880.fallback
    · exact Q337722.fallback
    · exact Q343434.fallback
    · exact Q342342.fallback
    · exact Q338520.fallback
    · exact Q343434.fallback
    · exact Q339150.fallback
    · exact Q343434.fallback
    · exact Q337722.fallback
    · exact Q343140.fallback
    · exact Q342930.fallback
    · exact Q342342.fallback
    · exact Q338910.fallback
    · exact Q337722.fallback
    · exact Q342210.fallback
    · exact Q343434.fallback
    · exact Q340860.fallback
    · exact Q340170.fallback
    · exact Q340170.fallback
    · exact Q341880.fallback
    · exact Q338520.fallback
    · exact Q339150.fallback
    · exact Q340860.fallback
    · exact Q342342.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N324
