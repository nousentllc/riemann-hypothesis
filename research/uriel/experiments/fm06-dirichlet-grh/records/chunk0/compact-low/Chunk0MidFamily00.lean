import FamilyRows
import Chunk0MidLift00
namespace FM06.Chunk0MidSum_64
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 64 entries 0 32 = (73018625092792528317956707/29872573366272000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 64 entries 32 16 = (1154266301733034881/8549957632000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 64 entries 48 17 = (188277390210451055781/6125389742080000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 64 entries 32 33 = (33111933416851188954473313/199782649132810240000000000 : Rat) := by
  rw [terms_split 64 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 64 entries 0 65 = (6791030019429924615674229016012428443/2601851040879626051862528000000000000 : Rat) := by
  rw [terms_split 64 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem cesaro : cesLo 64 = (6791030019429924615674229016012428443/2601851040879626051862528000000000000 : Rat) := by
  rw [ces_terms_cap 64 700 (by decide), primes_eq, entries_eq]
  exact s_0_65
end FM06.Chunk0MidSum_64
namespace FM06.Lower.C0.Chunk0Mid.N64
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨64, (8/1 : Rat), (8388609/1048576 : Rat), (20794415409/5000000000 : Rat), (133105919563/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6791030019429924615674229016012428443/2601851040879626051862528000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (912679889469/160000000000 : Rat)
theorem core_eq : coreData 64 = base := by
  unfold coreData; simp only [show 64<NP by decide,ite_true,FM06.Chunk0MidSum_64.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((228825234767+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,186343465160), (3,115605633356), (5,74197476376), (7,62129580983), (11,48637868116), (13,44353025275), (17,38174005739), (19,35847264981), (23,32146447010), (29,28117273563), (31,27044305912), (37,24372432691), (41,22930699954), (43,22288175741), (47,21129915401), (53,19646950672), (59,18400921031), (61,18026176823)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 287 300 228825234767 weights = [288, 290, 294] := by decide +kernel
theorem family (q : Nat) (lo : 287≤q) (hi : q<300) :
    sumDiv q (wList anchor) 0 ≤ 228825234767 ∨ Ankeny.Checker.checkGen q 64=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=228825234767) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q288.fallback
    · exact Q290.fallback
    · exact Q294.fallback
def rowData : List FM06.LowerRows.Row := [⟨287,288,8360,8366⟩, ⟨288,289,8366,8371⟩, ⟨289,290,8371,8376⟩, ⟨290,291,8376,8381⟩, ⟨291,292,8381,8386⟩, ⟨292,293,8386,8391⟩, ⟨293,294,8391,8396⟩, ⟨294,295,8396,8401⟩, ⟨295,296,8401,8406⟩, ⟨296,297,8406,8411⟩, ⟨297,298,8411,8416⟩, ⟨298,299,8416,8421⟩, ⟨299,300,8421,8426⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 287 300) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N64
namespace FM06.Chunk0MidSum_65
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 65 entries 0 16 = (4456342573244543/2329600000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 65 entries 16 17 = (18339688621302446238797/33339925632000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 65 entries 0 33 = (287407254499511351153437/116689739712000000000000 : Rat) := by
  rw [terms_split 65 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_16 : terms 65 entries 33 16 = (2773573205071651893/21708876800000000000 : Rat) := by
  decide +kernel
theorem s_49_17 : terms 65 entries 49 17 = (106673291493021702807/3110549478400000000000 : Rat) := by
  decide +kernel
theorem s_33_33 : terms 65 entries 33 33 = (128444894986810998022941/792594738380900000000000 : Rat) := by
  rw [terms_split 65 entries 33 16 17, s_33_16, s_49_17]
  decide +kernel
theorem s_0_66 : terms 65 entries 0 66 = (2052288073137439499294879140858691/781806202187387635776000000000000 : Rat) := by
  rw [terms_split 65 entries 0 33 33, s_0_33, s_33_33]
  decide +kernel
theorem cesaro : cesLo 65 = (2052288073137439499294879140858691/781806202187387635776000000000000 : Rat) := by
  rw [ces_terms_cap 65 700 (by decide), primes_eq, entries_eq]
  exact s_0_66
end FM06.Chunk0MidSum_65
namespace FM06.Lower.C0.Chunk0Mid.N65
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨65, (8453889/1048576 : Rat), (4226945/524288 : Rat), (21369727568649/5120000000000 : Rat), (667912291249/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2052288073137439499294879140858691/781806202187387635776000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (919394752783/160000000000 : Rat)
theorem core_eq : coreData 65 = base := by
  unfold coreData; simp only [show 65<NP by decide,ite_true,FM06.Chunk0MidSum_65.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((232050336309+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,187329651949), (3,116299702750), (5,74616366304), (7,62498170220), (11,48949186474), (13,44645808471), (17,38439631302), (19,36102497681), (23,32384899216), (29,28337038413), (31,27258997949), (37,24574295895), (41,23125494757), (43,22479787108), (47,21315722803), (53,19825186830), (59,18572669914), (61,18195942080)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 300 313 232050336309 weights = [300, 306, 308, 310, 312] := by decide +kernel
theorem family (q : Nat) (lo : 300≤q) (hi : q<313) :
    sumDiv q (wList anchor) 0 ≤ 232050336309 ∨ Ankeny.Checker.checkGen q 65=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=232050336309) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q300.fallback
    · exact Q306.fallback
    · exact Q308.fallback
    · exact Q310.fallback
    · exact Q312.fallback
def rowData : List FM06.LowerRows.Row := [⟨300,301,8426,8431⟩, ⟨301,302,8431,8436⟩, ⟨302,303,8436,8441⟩, ⟨303,304,8441,8445⟩, ⟨304,305,8445,8450⟩, ⟨305,306,8450,8455⟩, ⟨306,307,8455,8460⟩, ⟨307,308,8460,8465⟩, ⟨308,309,8465,8469⟩, ⟨309,310,8469,8474⟩, ⟨310,311,8474,8479⟩, ⟨311,312,8479,8484⟩, ⟨312,313,8484,8488⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 300 313) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N65
namespace FM06.Chunk0MidSum_66
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_16 : terms 66 entries 0 16 = (1534255868197439/800800000000000 : Rat) := by
  decide +kernel
theorem s_16_17 : terms 66 entries 16 17 = (62593784583627049647541/112842825216000000000000 : Rat) := by
  decide +kernel
theorem s_0_33 : terms 66 entries 0 33 = (25369871530249373115178711/10268697094656000000000000 : Rat) := by
  rw [terms_split 66 entries 0 16 17, s_0_16, s_16_17]
  decide +kernel
theorem s_33_17 : terms 66 entries 33 17 = (1852139479653831533/13092122624000000000 : Rat) := by
  decide +kernel
theorem s_50_17 : terms 66 entries 50 17 = (1182434061030513727/42971484160000000000 : Rat) := by
  decide +kernel
theorem s_33_34 : terms 66 entries 33 34 = (11605194584211553896877109/68675285639403520000000000 : Rat) := by
  rw [terms_split 66 entries 33 17 17, s_33_17, s_50_17]
  decide +kernel
theorem s_0_67 : terms 66 entries 0 67 = (2360812451659722133186384658730774239/894386295302371455327744000000000000 : Rat) := by
  rw [terms_split 66 entries 0 33 34, s_0_33, s_33_34]
  decide +kernel
theorem cesaro : cesLo 66 = (2360812451659722133186384658730774239/894386295302371455327744000000000000 : Rat) := by
  rw [ces_terms_cap 66 700 (by decide), primes_eq, entries_eq]
  exact s_0_67
end FM06.Chunk0MidSum_66
namespace FM06.Lower.C0.Chunk0Mid.N66
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨66, (8518671/1048576 : Rat), (532417/65536 : Rat), (42898878988767/10240000000000 : Rat), (67040328893/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2360812451659722133186384658730774239/894386295302371455327744000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (463217264419/80000000000 : Rat)
theorem core_eq : coreData 66 = base := by
  unfold coreData; simp only [show 66<NP by decide,ite_true,FM06.Chunk0MidSum_66.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((235048707748+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,188341640098), (3,117016856174), (5,75046944948), (7,62877785588), (11,49270685779), (13,44948471689), (17,38714665665), (19,36366947777), (23,32632243593), (29,28565309392), (31,27482085842), (37,24784266632), (41,23328230949), (43,22679263663), (47,21509253468), (53,20010954786), (59,18751781666), (61,18373017053)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 313 327 235048707748 weights = [315, 318, 320, 322, 324] := by decide +kernel
theorem family (q : Nat) (lo : 313≤q) (hi : q<327) :
    sumDiv q (wList anchor) 0 ≤ 235048707748 ∨ Ankeny.Checker.checkGen q 66=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=235048707748) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q315.fallback
    · exact Q318.fallback
    · exact Q320.fallback
    · exact Q322.fallback
    · exact Q324.fallback
def rowData : List FM06.LowerRows.Row := [⟨313,314,8488,8493⟩, ⟨314,315,8493,8498⟩, ⟨315,316,8498,8503⟩, ⟨316,317,8503,8507⟩, ⟨317,318,8507,8512⟩, ⟨318,319,8512,8517⟩, ⟨319,320,8517,8521⟩, ⟨320,321,8521,8526⟩, ⟨321,322,8526,8530⟩, ⟨322,323,8530,8535⟩, ⟨323,324,8535,8540⟩, ⟨324,325,8540,8544⟩, ⟨325,326,8544,8549⟩, ⟨326,327,8549,8553⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 313 327) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N66
