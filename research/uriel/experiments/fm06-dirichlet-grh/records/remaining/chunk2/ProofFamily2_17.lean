import LowerUnified
import NumericFamily2_17
import RemainingLift2_17
namespace FM06.LowerSum2_345
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 345 = (7076508926096457670284776093202865988620170105139422443395853851416162014010240942089600678666003696687404016220885770692937158857601252490471622344957/1656766210052557651684861381218809153921067773352305048423072002355648450877527207490476630135450753897574397844838609368796244327741023360000000000000 : Rat) := by
  rw [ces_terms_cap 345 700 (by decide), primes_eq, entries_eq]
  exact s_0_346
end FM06.LowerSum2_345
namespace FM06.Lower.C2.N345
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 345 = base := by
  unfold coreData; simp only [show 345<NP by decide,ite_true,FM06.LowerSum2_345.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 506636≤q) (hi : q<516112) :
    sumDiv q (wList anchor) 0 ≤ 916811408393 ∨ Ankeny.Checker.checkGen q 345=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=916811408393) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q510510.fallback
    · exact Q510510.fallback
    · exact Q512820.fallback
    · exact Q515130.fallback
    · exact Q508200.fallback
    · exact Q510510.fallback
    · exact Q512820.fallback
    · exact Q515130.fallback
    · exact Q510510.fallback
    · exact Q507780.fallback
    · exact Q513240.fallback
    · exact Q507780.fallback
    · exact Q510510.fallback
    · exact Q513240.fallback
    · exact Q515970.fallback
    · exact Q506940.fallback
    · exact Q514710.fallback
    · exact Q506730.fallback
    · exact Q511980.fallback
    · exact Q514290.fallback
    · exact Q512820.fallback
    · exact Q507990.fallback
    · exact Q514710.fallback
    · exact Q513240.fallback
    · exact Q511980.fallback
    · exact Q507990.fallback
    · exact Q506940.fallback
    · exact Q514290.fallback
    · exact Q506730.fallback
    · exact Q515130.fallback
    · exact Q510510.fallback
    · exact Q510510.fallback
    · exact Q514140.fallback
    · exact Q508530.fallback
    · exact Q507210.fallback
    · exact Q512820.fallback
    · exact Q514140.fallback
    · exact Q507210.fallback
    · exact Q508530.fallback
    · exact Q510510.fallback
    · exact Q511290.fallback
    · exact Q511290.fallback
    · exact Q507780.fallback
    · exact Q513240.fallback
    · exact Q513570.fallback
    · exact Q513570.fallback
    · exact Q506940.fallback
    · exact Q511290.fallback
    · exact Q514140.fallback
    · exact Q514710.fallback
    · exact Q513570.fallback
    · exact Q506730.fallback
    · exact Q511980.fallback
    · exact Q508530.fallback
    · exact Q507210.fallback
    · exact Q514290.fallback
    · exact Q507990.fallback
    · exact Q510510.fallback
    · exact Q510510.fallback
    · exact Q509124.fallback
    · exact Q509124.fallback
    · exact Q512820.fallback
    · exact Q510510.fallback
    · exact Q507780.fallback
    · exact Q513240.fallback
    · exact Q506940.fallback
    · exact Q509124.fallback
    · exact Q514710.fallback
    · exact Q511980.fallback
    · exact Q507990.fallback
    · exact Q510510.fallback
    · exact Q509124.fallback
    · exact Q514140.fallback
    · exact Q507210.fallback
    · exact Q511290.fallback
    · exact Q510510.fallback
    · exact Q510510.fallback
    · exact Q512820.fallback
    · exact Q510510.fallback
    · exact Q507780.fallback
    · exact Q510510.fallback
    · exact Q510510.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N345
namespace FM06.LowerSum2_346
open LLS.Check W03Uniform W03Analytic W03Uniform.Tables
theorem cesaro : cesLo 346 = (28324675422306910338070577905744460227383447555116546574947043652201806642751227345001127141272131817954265734372736667703390401529973797283233182190253/6627064840210230606739445524875236615684271093409220193692288009422593803510108829961906520541803015590297591379354437475184977310964093440000000000000 : Rat) := by
  rw [ces_terms_cap 346 700 (by decide), primes_eq, entries_eq]
  exact s_0_347
end FM06.LowerSum2_346
namespace FM06.Lower.C2.N346
open LLS.Check W03Uniform W03Analytic FM06.C11
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
theorem core_eq : coreData 346 = base := by
  unfold coreData; simp only [show 346<NP by decide,ite_true,FM06.LowerSum2_346.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]
  exact numeric_valid
theorem same_weights : wList anchor = weights := by
  rw [table anchor (by decide)]; exact numeric_weights
theorem family (q : Nat) (lo : 516112≤q) (hi : q<524288) :
    sumDiv q (wList anchor) 0 ≤ 919270071103 ∨ Ankeny.Checker.checkGen q 346=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [same_weights] at cnt ⊢
  rcases FM06.Numeric.passes_or_mem (budget:=919270071103) weights lo hi cnt with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q522060.fallback
    · exact Q517440.fallback
    · exact Q519750.fallback
    · exact Q522060.fallback
    · exact Q518700.fallback
    · exact Q521430.fallback
    · exact Q518700.fallback
    · exact Q521430.fallback
    · exact Q524160.fallback
    · exact Q517650.fallback
    · exact Q521220.fallback
    · exact Q522690.fallback
    · exact Q516810.fallback
    · exact Q523740.fallback
    · exact Q520590.fallback
    · exact Q523740.fallback
    · exact Q523110.fallback
    · exact Q523110.fallback
    · exact Q520590.fallback
    · exact Q521220.fallback
    · exact Q516810.fallback
    · exact Q522060.fallback
    · exact Q522690.fallback
    · exact Q521430.fallback
    · exact Q523380.fallback
    · exact Q516120.fallback
    · exact Q521730.fallback
    · exact Q520410.fallback
    · exact Q521730.fallback
    · exact Q523380.fallback
    · exact Q520410.fallback
    · exact Q522060.fallback
    · exact Q523770.fallback
    · exact Q518700.fallback
    · exact Q520260.fallback
    · exact Q520260.fallback
    · exact Q519870.fallback
    · exact Q519870.fallback
    · exact Q523380.fallback
    · exact Q523770.fallback
    · exact Q516120.fallback
    · exact Q517650.fallback
    · exact Q521730.fallback
    · exact Q521220.fallback
    · exact Q523770.fallback
    · exact Q520410.fallback
    · exact Q522690.fallback
    · exact Q520260.fallback
    · exact Q516810.fallback
    · exact Q523740.fallback
    · exact Q519870.fallback
    · exact Q520590.fallback
    · exact Q523110.fallback
    · exact Q522522.fallback
    · exact Q516516.fallback
    · exact Q522522.fallback
    · exact Q516516.fallback
    · exact Q522060.fallback
    · exact Q518700.fallback
    · exact Q522522.fallback
    · exact Q516516.fallback
    · exact Q517650.fallback
    · exact Q521220.fallback
    · exact Q523740.fallback
    · exact Q520590.fallback
    · exact Q523110.fallback
    · exact Q522522.fallback
    · exact Q516516.fallback
    · exact Q523380.fallback
    · exact Q516120.fallback
    · exact Q521730.fallback
    · exact Q520260.fallback
    · exact Q519870.fallback
    · exact Q518700.fallback
    · exact Q517650.fallback
theorem all_blocks : accepted 1024 blocks :=
  FM06.LightRows.all_accepted base anchor core_eq (by exact congrArg (fun l : Rat => {base with La := l, Lb := anchor.Lb}) (show base.La = 0 by decide +kernel)) (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C2.N346
