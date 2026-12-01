import FamilyRows
import Chunk0After24580Lift01
namespace FM06.Chunk0After24580Sum_207
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 207 entries 0 26 = (664403306596636165381/259598976000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 207 entries 26 26 = (95320994312598306375089/169191137185280000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 207 entries 0 52 = (332774610606554401389420499873/106565037756148608000000000000 : Rat) := by
  rw [terms_split 207 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 207 entries 52 26 = (819245902586091359606441/2925113973582720000000000 : Rat) := by
  decide +kernel
theorem s_78_26 : terms 207 entries 78 26 = (2173940154260804093021093/12482334746992742400000000 : Rat) := by
  decide +kernel
theorem s_52_52 : terms 207 entries 52 52 = (9389223459659562683011655684879805031/20670432400003168380659627520000000000 : Rat) := by
  rw [terms_split 207 entries 52 26 26, s_52_26, s_78_26]
  decide +kernel
theorem s_0_104 : terms 207 entries 0 104 = (44605740746488324623099084238480423066323754431671389/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [terms_split 207 entries 0 52 52, s_0_52, s_52_52]
  decide +kernel
theorem s_104_26 : terms 207 entries 104 26 = (460410323417909604352061/5081526646680000000000000 : Rat) := by
  decide +kernel
theorem s_130_26 : terms 207 entries 130 26 = (553862129988019344864673/9914228743226880000000000 : Rat) := by
  decide +kernel
theorem s_104_52 : terms 207 entries 104 52 = (111399130951529068609679478511616157/760558839673734273684160000000000000 : Rat) := by
  rw [terms_split 207 entries 104 26 26, s_104_26, s_130_26]
  decide +kernel
theorem s_156_26 : terms 207 entries 156 26 = (18366697920079874140419757/516679353488026560000000000 : Rat) := by
  decide +kernel
theorem s_182_26 : terms 207 entries 182 26 = (1606350808553120247289/255269562984960000000000 : Rat) := by
  decide +kernel
theorem s_156_52 : terms 207 entries 156 52 = (3622156091665195176271941999089003/86570909977053276771642880000000000 : Rat) := by
  rw [terms_split 207 entries 156 26 26, s_156_26, s_182_26]
  decide +kernel
theorem s_104_104 : terms 207 entries 104 104 = (302704760042012242644790846750794025151701095302209182971/1607477315469896142044755049153508120325034980000000000000 : Rat) := by
  rw [terms_split 207 entries 104 52 52, s_104_52, s_156_52]
  decide +kernel
theorem s_0_208 : terms 207 entries 0 208 = (63108295312133814498242869254038311635346769049954809786889189968420676465972952700583417555839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 207 entries 0 104 104, s_0_104, s_104_104]
  decide +kernel
theorem cesaro : cesLo 207 = (63108295312133814498242869254038311635346769049954809786889189968420676465972952700583417555839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 207 700 (by decide), primes_eq, entries_eq]
  exact s_0_208
end FM06.Chunk0After24580Sum_207
namespace FM06.Lower.C0.Chunk0After24580.N207
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨207, (15086381/1048576 : Rat), (7543191/524288 : Rat), (27303067432017/5120000000000 : Rat), (853329162113/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (63108295312133814498242869254038311635346769049954809786889189968420676465972952700583417555839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1631820089549/160000000000 : Rat)
theorem core_eq : coreData 207 = base := by
  unfold coreData; simp only [show 207<NP by decide,ite_true,FM06.Chunk0After24580Sum_207.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((605709328793+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,285643394462), (3,184705282812), (5,116125340452), (7,98930635484), (11,79666669341), (13,73533294595), (17,64667508765), (19,61320503692), (23,55983930869), (29,50150200255), (31,48591293315), (37,44697276085), (41,42587383224), (43,41644917463), (47,39941960120), (53,37752965127), (59,35905476231), (61,35347896804), (67,33832720577), (71,32927459680), (73,32503058023), (79,31324933397), (83,30610536537), (89,29629122398), (97,28461758527), (101,27928263401), (103,27676474016), (107,27185423847), (109,26952048784), (113,26502029896), (127,25088939997), (131,24725783524), (137,24211494879), (139,24048419472), (149,23273484522), (151,23126676595), (157,22707270441), (163,22306554042), (167,22054924810), (173,21686567014), (179,21339961993), (181,21229076668), (191,20691452905), (193,20590367504), (197,20391106957), (199,20292879727)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 26212 26468 605709328793 weights = [26220, 26250, 26280, 26334, 26390, 26400, 26418, 26460] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 26212≤q) (hi : q<26468) : sumDiv q (wList anchor) 0 ≤ 605709328793 ∨ Ankeny.Checker.checkGen q 207=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=605709328793) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q26220.fallback
    · exact Q26250.fallback
    · exact Q26280.fallback
    · exact Q26334.fallback
    · exact Q26390.fallback
    · exact Q26400.fallback
    · exact Q26418.fallback
    · exact Q26460.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 26468 26724 605709328793 weights = [26520, 26550, 26598, 26640, 26670, 26700, 26712] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 26468≤q) (hi : q<26724) : sumDiv q (wList anchor) 0 ≤ 605709328793 ∨ Ankeny.Checker.checkGen q 207=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=605709328793) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q26520.fallback
    · exact Q26550.fallback
    · exact Q26598.fallback
    · exact Q26640.fallback
    · exact Q26670.fallback
    · exact Q26700.fallback
    · exact Q26712.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 26724 26871 605709328793 weights = [26730, 26754, 26790, 26796, 26820, 26850] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 26724≤q) (hi : q<26871) : sumDiv q (wList anchor) 0 ≤ 605709328793 ∨ Ankeny.Checker.checkGen q 207=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=605709328793) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q26730.fallback
    · exact Q26754.fallback
    · exact Q26790.fallback
    · exact Q26796.fallback
    · exact Q26820.fallback
    · exact Q26850.fallback
theorem family (q : Nat) (lo : 26212≤q) (hi : q<26871) : sumDiv q (wList anchor) 0 ≤ 605709328793 ∨ Ankeny.Checker.checkGen q 207=true := by
  by_cases bound0 : q < 26468
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 26724
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨26212,26237,15030,15031⟩, ⟨26237,26262,15031,15033⟩, ⟨26262,26287,15033,15034⟩, ⟨26287,26312,15034,15035⟩, ⟨26312,26337,15035,15037⟩, ⟨26337,26362,15037,15038⟩, ⟨26362,26387,15038,15040⟩, ⟨26387,26412,15040,15041⟩, ⟨26412,26437,15041,15042⟩, ⟨26437,26462,15042,15044⟩, ⟨26462,26487,15044,15045⟩, ⟨26487,26512,15045,15047⟩, ⟨26512,26537,15047,15048⟩, ⟨26537,26562,15048,15049⟩, ⟨26562,26587,15049,15051⟩, ⟨26587,26612,15051,15052⟩, ⟨26612,26637,15052,15053⟩, ⟨26637,26663,15053,15055⟩, ⟨26663,26689,15055,15056⟩, ⟨26689,26715,15056,15058⟩, ⟨26715,26741,15058,15059⟩, ⟨26741,26767,15059,15061⟩, ⟨26767,26793,15061,15062⟩, ⟨26793,26819,15062,15064⟩, ⟨26819,26845,15064,15065⟩, ⟨26845,26871,15065,15066⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 26212 26871) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N207
namespace FM06.Chunk0After24580Sum_208
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 208 entries 0 26 = (7088512606119947039789/2769055744000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 208 entries 26 26 = (2071052526434997752252857/3672183290560512000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 208 entries 0 52 = (5326353210042053893637604312643/1705040604098377728000000000000 : Rat) := by
  rw [terms_split 208 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 208 entries 52 26 = (1583907358288078503543813/5643350321207705600000000 : Rat) := by
  decide +kernel
theorem s_78_26 : terms 208 entries 78 26 = (1973391244613247232648799857/11288372292932567040000000000 : Rat) := by
  decide +kernel
theorem s_52_52 : terms 208 entries 52 52 = (170289694284455545477035774537530997997/373865212104405132450191523840000000000 : Rat) := by
  rw [terms_split 208 entries 52 26 26, s_52_26, s_78_26]
  decide +kernel
theorem s_0_104 : terms 208 entries 0 104 = (357085245115598671081233987724383462879455608757171687/99762020341587641513710066019040294884352000000000000 : Rat) := by
  rw [terms_split 208 entries 0 52 52, s_0_52, s_52_52]
  decide +kernel
theorem s_104_26 : terms 208 entries 104 26 = (44681982830903853592045089/490183208120320000000000000 : Rat) := by
  decide +kernel
theorem s_130_26 : terms 208 entries 130 26 = (6747170924853958319212053/119545482816880640000000000 : Rat) := by
  decide +kernel
theorem s_104_52 : terms 208 entries 104 52 = (2030329566466588470643097784834080019/13756194665403193819678720000000000000 : Rat) := by
  rw [terms_split 208 entries 104 26 26, s_104_26, s_130_26]
  decide +kernel
theorem s_156_26 : terms 208 entries 156 26 = (69628817907550809439305687/1916955282506301440000000000 : Rat) := by
  decide +kernel
theorem s_182_27 : terms 208 entries 182 27 = (5219250802807530680157/769508247838720000000000 : Rat) := by
  decide +kernel
theorem s_156_53 : terms 208 entries 156 53 = (119412973377944456419731838865153289/2770269119265704856692572160000000000 : Rat) := by
  rw [terms_split 208 entries 156 26 27, s_156_26, s_182_27]
  decide +kernel
theorem s_104_105 : terms 208 entries 104 105 = (3411972002364468874381946630464318951766458673359329850737/17891921424360583146237273590578177339269954560000000000000 : Rat) := by
  rw [terms_split 208 entries 104 52 53, s_104_52, s_156_53]
  decide +kernel
theorem s_0_209 : terms 208 entries 0 209 = (252754145421861546018513716386002990225239330803235422471421526114035510588966722220667592827731/67042301272804545693454682959436481639893090598054282185544441471357832276408634880000000000000 : Rat) := by
  rw [terms_split 208 entries 0 104 105, s_0_104, s_104_105]
  decide +kernel
theorem cesaro : cesLo 208 = (252754145421861546018513716386002990225239330803235422471421526114035510588966722220667592827731/67042301272804545693454682959436481639893090598054282185544441471357832276408634880000000000000 : Rat) := by
  rw [ces_terms_cap 208 700 (by decide), primes_eq, entries_eq]
  exact s_0_209
end FM06.Chunk0After24580Sum_208
namespace FM06.Lower.C0.Chunk0After24580.N208
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨208, (7561389/524288 : Rat), (15122779/1048576 : Rat), (10930931033331/2048000000000 : Rat), (427043645921/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (252754145421861546018513716386002990225239330803235422471421526114035510588966722220667592827731/67042301272804545693454682959436481639893090598054282185544441471357832276408634880000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1635719042441/160000000000 : Rat)
theorem core_eq : coreData 208 = base := by
  unfold coreData; simp only [show 208<NP by decide,ite_true,FM06.Chunk0After24580Sum_208.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((608097963275+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,286154289125), (3,185054275121), (5,116339630992), (7,99117819791), (11,79823611992), (13,73680637066), (17,64800992321), (19,61448759328), (23,56103856044), (29,50261011460), (31,48699667917), (37,44799553302), (41,42686350722), (43,41742403720), (47,40036766344), (53,37844318478), (59,35993904384), (61,35435440773), (67,33917853602), (71,33011148222), (73,32586067901), (79,31406054743), (83,30690508800), (89,29707510801), (97,28538254214), (101,28003890727), (103,27751690296), (107,27259837786), (109,27026080413), (113,26575322997), (127,25159900713), (131,24796141175), (137,24280995634), (139,24117647769), (149,23341413345), (151,23194358276), (157,22774244237), (163,22372848927), (167,22120792048), (173,21751806205), (179,21404608070), (181,21293532556), (191,20754983109), (193,20653723072), (197,20454117621), (199,20355720034)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 26871 27127 608097963275 weights = [26880, 26910, 26928, 26970, 27030, 27048, 27060, 27090, 27120] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 26871≤q) (hi : q<27127) : sumDiv q (wList anchor) 0 ≤ 608097963275 ∨ Ankeny.Checker.checkGen q 208=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=608097963275) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q26880.fallback
    · exact Q26910.fallback
    · exact Q26928.fallback
    · exact Q26970.fallback
    · exact Q27030.fallback
    · exact Q27048.fallback
    · exact Q27060.fallback
    · exact Q27090.fallback
    · exact Q27120.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 27127 27383 608097963275 weights = [27132, 27150, 27170, 27180, 27258, 27270, 27300, 27342, 27360, 27370] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 27127≤q) (hi : q<27383) : sumDiv q (wList anchor) 0 ≤ 608097963275 ∨ Ankeny.Checker.checkGen q 208=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=608097963275) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q27132.fallback
    · exact Q27150.fallback
    · exact Q27170.fallback
    · exact Q27180.fallback
    · exact Q27258.fallback
    · exact Q27270.fallback
    · exact Q27300.fallback
    · exact Q27342.fallback
    · exact Q27360.fallback
    · exact Q27370.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 27383 27521 608097963275 weights = [27390, 27450, 27456, 27510] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 27383≤q) (hi : q<27521) : sumDiv q (wList anchor) 0 ≤ 608097963275 ∨ Ankeny.Checker.checkGen q 208=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=608097963275) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q27390.fallback
    · exact Q27450.fallback
    · exact Q27456.fallback
    · exact Q27510.fallback
theorem family (q : Nat) (lo : 26871≤q) (hi : q<27521) : sumDiv q (wList anchor) 0 ≤ 608097963275 ∨ Ankeny.Checker.checkGen q 208=true := by
  by_cases bound0 : q < 27127
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 27383
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨26871,26897,15066,15068⟩, ⟨26897,26923,15068,15069⟩, ⟨26923,26949,15069,15071⟩, ⟨26949,26975,15071,15072⟩, ⟨26975,27001,15072,15074⟩, ⟨27001,27027,15074,15075⟩, ⟨27027,27053,15075,15076⟩, ⟨27053,27079,15076,15078⟩, ⟨27079,27105,15078,15079⟩, ⟨27105,27131,15079,15081⟩, ⟨27131,27157,15081,15082⟩, ⟨27157,27183,15082,15083⟩, ⟨27183,27209,15083,15085⟩, ⟨27209,27235,15085,15086⟩, ⟨27235,27261,15086,15088⟩, ⟨27261,27287,15088,15089⟩, ⟨27287,27313,15089,15090⟩, ⟨27313,27339,15090,15092⟩, ⟨27339,27365,15092,15093⟩, ⟨27365,27391,15093,15095⟩, ⟨27391,27417,15095,15096⟩, ⟨27417,27443,15096,15098⟩, ⟨27443,27469,15098,15099⟩, ⟨27469,27495,15099,15100⟩, ⟨27495,27521,15100,15102⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 26871 27521) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N208
namespace FM06.Chunk0After24580Sum_209
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 209 entries 0 26 = (152325117514445447717/59491432000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 209 entries 26 26 = (473448085390425474273589/838599549527040000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 209 entries 0 52 = (3663202056080875797208824666053/1172215415317634688000000000000 : Rat) := by
  rw [terms_split 209 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 209 entries 52 26 = (19935782295135769958040741/70881022664207360000000000 : Rat) := by
  decide +kernel
theorem s_78_27 : terms 209 entries 78 27 = (995118175195885390789308007/5671321656785832960000000000 : Rat) := by
  decide +kernel
theorem s_52_53 : terms 209 entries 52 53 = (42893341573759740664965436686806376359/93915660252188308512127438080000000000 : Rat) := by
  rw [terms_split 209 entries 52 26 27, s_52_26, s_78_27]
  decide +kernel
theorem s_0_105 : terms 209 entries 0 105 = (491318126920423563118034574963289078684351288842997379/137172777969683007081351340776180405465984000000000000 : Rat) := by
  rw [terms_split 209 entries 0 52 53, s_0_52, s_52_53]
  decide +kernel
theorem s_105_26 : terms 209 entries 105 26 = (2052935209713108416649651/22388175370880000000000000 : Rat) := by
  decide +kernel
theorem s_131_26 : terms 209 entries 131 26 = (684799628985168450004803/12012022071503872000000000 : Rat) := by
  decide +kernel
theorem s_105_52 : terms 209 entries 105 52 = (2458701884934992471665029852223767/16533887818994223340960000000000000 : Rat) := by
  rw [terms_split 209 entries 105 26 26, s_105_26, s_131_26]
  decide +kernel
theorem s_157_26 : terms 209 entries 157 26 = (464373882716243543340899763/12520114188869281280000000000 : Rat) := by
  decide +kernel
theorem s_183_27 : terms 209 entries 183 27 = (5619449179955700618447/773207806722560000000000 : Rat) := by
  decide +kernel
theorem s_157_53 : terms 209 entries 157 53 = (4560126948514673477092169951338461/102802955597750766166325920000000000 : Rat) := by
  rw [terms_split 209 entries 157 26 27, s_157_26, s_183_27]
  decide +kernel
theorem s_105_105 : terms 209 entries 105 105 = (2050990300701201263321851384543543323821953081082929716879/10623328345714096243078381194405792795191535520000000000000 : Rat) := by
  rw [terms_split 209 entries 105 52 53, s_105_52, s_157_53]
  decide +kernel
theorem s_0_210 : terms 209 entries 0 210 = (63268009541922972176024653438078375478029230670793484742305150202854608003809272258031876650839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 209 entries 0 105 105, s_0_105, s_105_105]
  decide +kernel
theorem cesaro : cesLo 209 = (63268009541922972176024653438078375478029230670793484742305150202854608003809272258031876650839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 209 700 (by decide), primes_eq, entries_eq]
  exact s_0_210
end FM06.Chunk0After24580Sum_209
namespace FM06.Lower.C0.Chunk0After24580.N209
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨209, (15159087/1048576 : Rat), (947443/65536 : Rat), (13675793867319/2560000000000 : Rat), (854845421571/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (63268009541922972176024653438078375478029230670793484742305150202854608003809272258031876650839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (81986314979/8000000000 : Rat)
theorem core_eq : coreData 209 = base := by
  unfold coreData; simp only [show 209<NP by decide,ite_true,FM06.Chunk0After24580Sum_209.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((610405314059+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,286664763827), (3,185403144971), (5,116553777999), (7,99304907117), (11,79980508063), (13,73827948484), (17,64934466704), (19,61577013847), (23,56223792646), (29,50371847376), (31,48808070679), (37,44901867131), (41,42785359281), (43,41839933002), (47,40131619086), (53,37935722725), (59,36082387042), (61,35523040309), (67,34003045064), (71,33094896878), (73,32669138672), (79,31487239109), (83,30770545354), (89,29785965213), (97,28614817910), (101,28079586958), (103,27826975910), (107,27334321864), (109,27100182567), (113,26648687357), (127,25230934931), (131,24866572889), (137,24350571244), (139,24186951172), (149,23409418435), (151,23262116438), (157,22841295133), (163,22439221489), (167,22186737330), (173,21817123957), (179,21469333197), (181,21358067652), (191,20818593257), (193,20717158724), (197,20517208640), (199,20418640828)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 27521 27777 610405314059 weights = [27540, 27552, 27588, 27600, 27636, 27690, 27720, 27750] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 27521≤q) (hi : q<27777) : sumDiv q (wList anchor) 0 ≤ 610405314059 ∨ Ankeny.Checker.checkGen q 209=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=610405314059) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q27540.fallback
    · exact Q27552.fallback
    · exact Q27588.fallback
    · exact Q27600.fallback
    · exact Q27636.fallback
    · exact Q27690.fallback
    · exact Q27720.fallback
    · exact Q27750.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 27777 28033 610405314059 weights = [27810, 27840, 27846, 27900, 27930, 27972, 28014] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 27777≤q) (hi : q<28033) : sumDiv q (wList anchor) 0 ≤ 610405314059 ∨ Ankeny.Checker.checkGen q 209=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=610405314059) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q27810.fallback
    · exact Q27840.fallback
    · exact Q27846.fallback
    · exact Q27900.fallback
    · exact Q27930.fallback
    · exact Q27972.fallback
    · exact Q28014.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 28033 28218 610405314059 weights = [28050, 28080, 28140, 28182, 28200, 28210] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 28033≤q) (hi : q<28218) : sumDiv q (wList anchor) 0 ≤ 610405314059 ∨ Ankeny.Checker.checkGen q 209=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=610405314059) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q28050.fallback
    · exact Q28080.fallback
    · exact Q28140.fallback
    · exact Q28182.fallback
    · exact Q28200.fallback
    · exact Q28210.fallback
theorem family (q : Nat) (lo : 27521≤q) (hi : q<28218) : sumDiv q (wList anchor) 0 ≤ 610405314059 ∨ Ankeny.Checker.checkGen q 209=true := by
  by_cases bound0 : q < 27777
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 28033
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨27521,27547,15102,15103⟩, ⟨27547,27573,15103,15104⟩, ⟨27573,27599,15104,15106⟩, ⟨27599,27625,15106,15107⟩, ⟨27625,27651,15107,15109⟩, ⟨27651,27678,15109,15110⟩, ⟨27678,27705,15110,15112⟩, ⟨27705,27732,15112,15113⟩, ⟨27732,27759,15113,15114⟩, ⟨27759,27786,15114,15116⟩, ⟨27786,27813,15116,15117⟩, ⟨27813,27840,15117,15119⟩, ⟨27840,27867,15119,15120⟩, ⟨27867,27894,15120,15122⟩, ⟨27894,27921,15122,15123⟩, ⟨27921,27948,15123,15124⟩, ⟨27948,27975,15124,15126⟩, ⟨27975,28002,15126,15127⟩, ⟨28002,28029,15127,15129⟩, ⟨28029,28056,15129,15130⟩, ⟨28056,28083,15130,15132⟩, ⟨28083,28110,15132,15133⟩, ⟨28110,28137,15133,15134⟩, ⟨28137,28164,15134,15136⟩, ⟨28164,28191,15136,15137⟩, ⟨28191,28218,15137,15139⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 27521 28218) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N209
