import FamilyRows
import Chunk0After24580Lift02
namespace FM06.Chunk0After24580Sum_210
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 210 entries 0 26 = (886444562076250980063/346131968000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 210 entries 26 26 = (498878720238272957465411/882736367923200000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 210 entries 0 52 = (666277013338348377872823630911/213130075512297216000000000000 : Rat) := by
  rw [terms_split 210 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 210 entries 52 26 = (13381815074447039081189213/47480110875545600000000000 : Rat) := by
  decide +kernel
theorem s_78_27 : terms 210 entries 78 27 = (669027152056764776836144057/3798971444736921600000000000 : Rat) := by
  decide +kernel
theorem s_52_53 : terms 210 entries 52 53 = (460952102148326346247167250551786701/1006560186434936895058207948800000000 : Rat) := by
  rw [terms_split 210 entries 52 26 27, s_52_26, s_78_27]
  decide +kernel
theorem s_0_105 : terms 210 entries 0 105 = (22347315357072690358031500399454797512236912257970087/6235126271349227594606879126190018430272000000000000 : Rat) := by
  rw [terms_split 210 entries 0 52 53, s_0_52, s_52_53]
  decide +kernel
theorem s_105_26 : terms 210 entries 105 26 = (3043144426431527782702637/32993100546560000000000000 : Rat) := by
  decide +kernel
theorem s_131_27 : terms 210 entries 131 27 = (103747465930446461689542863/1579092375189324800000000000 : Rat) := by
  decide +kernel
theorem s_105_53 : terms 210 entries 105 53 = (45917169281651477819674829377953919703/290731883409194423227440640000000000000 : Rat) := by
  rw [terms_split 210 entries 105 26 27, s_105_26, s_131_27]
  decide +kernel
theorem s_158_26 : terms 210 entries 158 26 = (3175534530866291328375351/106836679757516800000000000 : Rat) := by
  decide +kernel
theorem s_184_27 : terms 210 entries 184 27 = (2006549185701290185579/258969121868800000000000 : Rat) := by
  decide +kernel
theorem s_158_53 : terms 210 entries 158 53 = (1157074153675189823541877301362931/30878795915382060504535040000000000 : Rat) := by
  rw [terms_split 210 entries 158 26 27, s_158_26, s_184_27]
  decide +kernel
theorem s_105_106 : terms 210 entries 105 106 = (3059195813340984014613076981591983991680131520931841298873/15655431246315510252957614391755905171861210240000000000000 : Rat) := by
  rw [terms_split 210 entries 105 53 53, s_105_53, s_158_53]
  decide +kernel
theorem s_0_211 : terms 210 entries 0 211 = (63346725840890485602931389928783835514779872469635403113188730604111331404600029754202902919089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 210 entries 0 105 106, s_0_105, s_105_106]
  decide +kernel
theorem cesaro : cesLo 210 = (63346725840890485602931389928783835514779872469635403113188730604111331404600029754202902919089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 210 700 (by decide), primes_eq, entries_eq]
  exact s_0_211
end FM06.Chunk0After24580Sum_210
namespace FM06.Lower.C0.Chunk0After24580.N210
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨210, (15195309/1048576 : Rat), (7597655/524288 : Rat), (54751695771897/10240000000000 : Rat), (8556035513/1600000000 : Rat), (0/1 : Rat), (0/1 : Rat), (63346725840890485602931389928783835514779872469635403113188730604111331404600029754202902919089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (205453156559/20000000000 : Rat)
theorem core_eq : coreData 210 = base := by
  unfold coreData; simp only [show 210<NP by decide,ite_true,FM06.Chunk0After24580Sum_210.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((612767964433+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,287174825092), (3,185751895701), (5,116767784035), (7,99491899528), (11,80137359082), (13,73975230210), (17,65067933041), (19,61705268291), (23,56343741582), (29,50482708769), (31,48916502330), (37,45004218211), (41,42884409490), (43,41937505878), (47,40226518880), (53,38027178353), (59,36170924655), (61,35610695848), (67,34088295370), (71,33178706034), (73,32752270714), (79,31568486852), (83,30850646541), (89,29864485960), (97,28691449920), (101,28155352388), (103,27902331147), (107,27408876361), (109,27174355523), (113,26722123245), (127,25302042895), (131,24937078907), (137,24420221939), (139,24256329909), (149,23477500006), (151,23329951294), (157,22908423337), (163,22505671928), (167,22252760852), (173,21882520461), (179,21534137559), (181,21422682138), (191,20882283523), (193,20780674635), (197,20580380187), (199,20481642280)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 28218 28474 612767964433 weights = [28290, 28314, 28320, 28350, 28380, 28392, 28440, 28470] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 28218≤q) (hi : q<28474) : sumDiv q (wList anchor) 0 ≤ 612767964433 ∨ Ankeny.Checker.checkGen q 210=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=612767964433) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q28290.fallback
    · exact Q28314.fallback
    · exact Q28320.fallback
    · exact Q28350.fallback
    · exact Q28380.fallback
    · exact Q28392.fallback
    · exact Q28440.fallback
    · exact Q28470.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 28474 28730 612767964433 weights = [28490, 28500, 28560, 28620, 28644, 28710, 28728] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 28474≤q) (hi : q<28730) : sumDiv q (wList anchor) 0 ≤ 612767964433 ∨ Ankeny.Checker.checkGen q 210=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=612767964433) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q28490.fallback
    · exact Q28500.fallback
    · exact Q28560.fallback
    · exact Q28620.fallback
    · exact Q28644.fallback
    · exact Q28710.fallback
    · exact Q28728.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 28730 28929 612767964433 weights = [28770, 28830, 28842, 28860, 28890, 28896] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 28730≤q) (hi : q<28929) : sumDiv q (wList anchor) 0 ≤ 612767964433 ∨ Ankeny.Checker.checkGen q 210=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=612767964433) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q28770.fallback
    · exact Q28830.fallback
    · exact Q28842.fallback
    · exact Q28860.fallback
    · exact Q28890.fallback
    · exact Q28896.fallback
theorem family (q : Nat) (lo : 28218≤q) (hi : q<28929) : sumDiv q (wList anchor) 0 ≤ 612767964433 ∨ Ankeny.Checker.checkGen q 210=true := by
  by_cases bound0 : q < 28474
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 28730
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨28218,28245,15139,15140⟩, ⟨28245,28272,15140,15141⟩, ⟨28272,28299,15141,15143⟩, ⟨28299,28326,15143,15144⟩, ⟨28326,28353,15144,15146⟩, ⟨28353,28380,15146,15147⟩, ⟨28380,28407,15147,15149⟩, ⟨28407,28434,15149,15150⟩, ⟨28434,28461,15150,15151⟩, ⟨28461,28488,15151,15153⟩, ⟨28488,28515,15153,15154⟩, ⟨28515,28542,15154,15156⟩, ⟨28542,28569,15156,15157⟩, ⟨28569,28596,15157,15158⟩, ⟨28596,28623,15158,15160⟩, ⟨28623,28650,15160,15161⟩, ⟨28650,28677,15161,15162⟩, ⟨28677,28705,15162,15164⟩, ⟨28705,28733,15164,15165⟩, ⟨28733,28761,15165,15167⟩, ⟨28761,28789,15167,15168⟩, ⟨28789,28817,15168,15170⟩, ⟨28817,28845,15170,15171⟩, ⟨28845,28873,15171,15173⟩, ⟨28873,28901,15173,15174⟩, ⟨28901,28929,15174,15175⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 28218 28929) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N210
namespace FM06.Chunk0After24580Sum_211
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 211 entries 0 26 = (46769843293614936800647/18258461312000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 211 entries 26 27 = (658565523213631486220519/1164108585198720000000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 211 entries 0 53 = (70317333735516519206325293836303/22485222966547356288000000000000 : Rat) := by
  rw [terms_split 211 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_26 : terms 211 entries 53 26 = (10104831464102673642763449/35779654981214720000000000 : Rat) := by
  decide +kernel
theorem s_79_27 : terms 211 entries 79 27 = (252990820243602234929781041/1431398169356232960000000000 : Rat) := by
  decide +kernel
theorem s_53_53 : terms 211 entries 53 53 = (87070355158102898512756845583307260157/189628749408724718622573104640000000000 : Rat) := by
  rw [terms_split 211 entries 53 26 27, s_53_26, s_79_27]
  decide +kernel
theorem s_0_106 : terms 211 entries 0 106 = (9436700488453012201503803411239537415276331808677922879/2631223286509374044924102991252187777574784000000000000 : Rat) := by
  rw [terms_split 211 entries 0 53 53, s_0_53, s_53_53]
  decide +kernel
theorem s_106_26 : terms 211 entries 106 26 = (1740525076135586657660912307/16285040932276160000000000000 : Rat) := by
  decide +kernel
theorem s_132_27 : terms 211 entries 132 27 = (3797966868278466145186437/72669245619399680000000000 : Rat) := by
  decide +kernel
theorem s_106_53 : terms 211 entries 106 53 = (348660934119084706963735075265163686511/2190872407119286546463927680000000000000 : Rat) := by
  rw [terms_split 211 entries 106 26 27, s_106_26, s_132_27]
  decide +kernel
theorem s_159_26 : terms 211 entries 159 26 = (4888874866071280021962561/161018138777400320000000000 : Rat) := by
  decide +kernel
theorem s_185_27 : terms 211 entries 185 27 = (6419845934252040495027/780606924490240000000000 : Rat) := by
  decide +kernel
theorem s_159_53 : terms 211 entries 159 53 = (8978823343069572245034272335145583/232693783505200527373460480000000000 : Rat) := by
  rw [terms_split 211 entries 159 26 27, s_159_26, s_185_27]
  decide +kernel
theorem s_106_106 : terms 211 entries 106 106 = (11663521946200773161327894746950391656580244461032696298713/58987428445938797560251011368937428415405631440000000000000 : Rat) := by
  rw [terms_split 211 entries 106 53 53, s_106_53, s_159_53]
  decide +kernel
theorem s_0_212 : terms 211 entries 0 212 = (13382610858912102768442031201530830441299437227051030996397490461330146117135874594836557005992029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [terms_split 211 entries 0 106 106, s_0_106, s_106_106]
  decide +kernel
theorem cesaro : cesLo 211 = (13382610858912102768442031201530830441299437227051030996397490461330146117135874594836557005992029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat) := by
  rw [ces_terms_cap 211 700 (by decide), primes_eq, entries_eq]
  exact s_0_212
end FM06.Chunk0After24580Sum_211
namespace FM06.Lower.C0.Chunk0After24580.N211
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨211, (7615723/524288 : Rat), (15231447/1048576 : Rat), (27400108037259/5120000000000 : Rat), (856361681029/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13382610858912102768442031201530830441299437227051030996397490461330146117135874594836557005992029/3536481392140439785329734526110274406504360529047363385287469287614125652580555489920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (411881051341/40000000000 : Rat)
theorem core_eq : coreData 211 = base := by
  unfold coreData; simp only [show 211<NP by decide,ite_true,FM06.Chunk0After24580Sum_211.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((615117802636+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,287684487370), (3,186100534849), (5,116981654720), (7,99678801553), (11,80294168397), (13,74122485229), (17,65201393807), (19,61833524945), (23,56463704843), (29,50593597318), (31,49024964470), (37,45106607943), (41,42983502648), (43,42035123598), (47,40321466894), (53,38118686429), (59,36259518204), (61,35698408349), (67,34173605409), (71,33262576542), (73,32835464860), (79,31649798754), (83,30930813115), (89,29943073753), (97,28768150910), (101,28231187661), (103,27977756642), (107,27483501895), (109,27248599888), (113,26795631251), (127,25373225142), (131,25007659751), (137,24489948225), (139,24325784479), (149,23545658531), (151,23397863312), (157,22975629301), (163,22572200684), (167,22318863045), (173,21947996135), (179,21599021564), (181,21487376419), (191,20946054296), (193,20844271186), (197,20643632637), (199,20544724762), (211,19979468521)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 28929 29185 615117802636 weights = [28938, 28980, 29040, 29070, 29100, 29106, 29172] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 28929≤q) (hi : q<29185) : sumDiv q (wList anchor) 0 ≤ 615117802636 ∨ Ankeny.Checker.checkGen q 211=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=615117802636) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q28938.fallback
    · exact Q28980.fallback
    · exact Q29040.fallback
    · exact Q29070.fallback
    · exact Q29100.fallback
    · exact Q29106.fallback
    · exact Q29172.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 29185 29441 615117802636 weights = [29190, 29232, 29250, 29260, 29274, 29280, 29370, 29400, 29430] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 29185≤q) (hi : q<29441) : sumDiv q (wList anchor) 0 ≤ 615117802636 ∨ Ankeny.Checker.checkGen q 211=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=615117802636) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q29190.fallback
    · exact Q29232.fallback
    · exact Q29250.fallback
    · exact Q29260.fallback
    · exact Q29274.fallback
    · exact Q29280.fallback
    · exact Q29370.fallback
    · exact Q29400.fallback
    · exact Q29430.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 29441 29629 615117802636 weights = [29484, 29520, 29526, 29568, 29580, 29610] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 29441≤q) (hi : q<29629) : sumDiv q (wList anchor) 0 ≤ 615117802636 ∨ Ankeny.Checker.checkGen q 211=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=615117802636) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q29484.fallback
    · exact Q29520.fallback
    · exact Q29526.fallback
    · exact Q29568.fallback
    · exact Q29580.fallback
    · exact Q29610.fallback
theorem family (q : Nat) (lo : 28929≤q) (hi : q<29629) : sumDiv q (wList anchor) 0 ≤ 615117802636 ∨ Ankeny.Checker.checkGen q 211=true := by
  by_cases bound0 : q < 29185
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 29441
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨28929,28957,15175,15177⟩, ⟨28957,28985,15177,15178⟩, ⟨28985,29013,15178,15180⟩, ⟨29013,29041,15180,15181⟩, ⟨29041,29069,15181,15183⟩, ⟨29069,29097,15183,15184⟩, ⟨29097,29125,15184,15185⟩, ⟨29125,29153,15185,15187⟩, ⟨29153,29181,15187,15188⟩, ⟨29181,29209,15188,15190⟩, ⟨29209,29237,15190,15191⟩, ⟨29237,29265,15191,15192⟩, ⟨29265,29293,15192,15194⟩, ⟨29293,29321,15194,15195⟩, ⟨29321,29349,15195,15197⟩, ⟨29349,29377,15197,15198⟩, ⟨29377,29405,15198,15200⟩, ⟨29405,29433,15200,15201⟩, ⟨29433,29461,15201,15202⟩, ⟨29461,29489,15202,15204⟩, ⟨29489,29517,15204,15205⟩, ⟨29517,29545,15205,15207⟩, ⟨29545,29573,15207,15208⟩, ⟨29573,29601,15208,15209⟩, ⟨29601,29629,15209,15211⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 28929 29629) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N211
namespace FM06.Chunk0After24580Sum_212
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 212 entries 0 26 = (94002694156453394295973/36689988608000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 212 entries 26 27 = (10597643617832475452282977/18714010999971840000000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 212 entries 0 53 = (70675581070506458736004106426951/22591788004303504896000000000000 : Rat) := by
  rw [terms_split 212 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_26 : terms 212 entries 53 26 = (767796348858118337708301/2713149192888320000000000 : Rat) := by
  decide +kernel
theorem s_79_27 : terms 212 entries 79 27 = (408154333545468285673612897/2301091275097792512000000000 : Rat) := by
  decide +kernel
theorem s_53_53 : terms 212 entries 53 53 = (3309894006165834230346031384458660901/7189715617392406393272913920000000000 : Rat) := by
  rw [terms_split 212 entries 53 26 27, s_53_26, s_79_27]
  decide +kernel
theorem s_0_106 : terms 212 entries 0 106 = (89504986103165042005984685421774149768048683669890653/24940505085396910378427516504760073721088000000000000 : Rat) := by
  rw [terms_split 212 entries 0 53 53, s_0_53, s_53_53]
  decide +kernel
theorem s_106_26 : terms 212 entries 106 26 = (7036808602875365528137619001/65448884884218880000000000000 : Rat) := by
  decide +kernel
theorem s_132_27 : terms 212 entries 132 27 = (3856659079343259030801759/73013649627074560000000000 : Rat) := by
  decide +kernel
theorem s_106_53 : terms 212 entries 106 53 = (705886197251566660559817860391345950499/4402511377339229837444101120000000000000 : Rat) := by
  rw [terms_split 212 entries 106 26 27, s_106_26, s_132_27]
  decide +kernel
theorem s_159_27 : terms 212 entries 159 27 = (10028895871686246102724191/323562515837050880000000000 : Rat) := by
  decide +kernel
theorem s_186_27 : terms 212 entries 186 27 = (116706227868738947726469/13239093439354470400000000 : Rat) := by
  decide +kernel
theorem s_159_54 : terms 212 entries 159 54 = (3927790809300187663992215871431488839/98662164206205023606347243520000000000 : Rat) := by
  rw [terms_split 212 entries 159 27 27, s_159_27, s_186_27]
  decide +kernel
theorem s_106_107 : terms 212 entries 106 107 = (20023309356086065679690538440036175782522116662244286064741123/100042678644312200662185715281717878592527950922240000000000000 : Rat) := by
  rw [terms_split 212 entries 106 53 54, s_106_53, s_159_54]
  decide +kernel
theorem s_0_213 : terms 212 entries 0 213 = (53597321812661634279218520874365168053518066220619604949299632337920427415458175174362896268399241/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat) := by
  rw [terms_split 212 entries 0 106 107, s_0_106, s_106_107]
  decide +kernel
theorem cesaro : cesLo 212 = (53597321812661634279218520874365168053518066220619604949299632337920427415458175174362896268399241/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat) := by
  rw [ces_terms_cap 212 700 (by decide), primes_eq, entries_eq]
  exact s_0_213
end FM06.Chunk0After24580Sum_212
namespace FM06.Lower.C0.Chunk0After24580.N212
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨212, (15267497/1048576 : Rat), (7633749/524288 : Rat), (54848736377139/10240000000000 : Rat), (428559905379/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (53597321812661634279218520874365168053518066220619604949299632337920427415458175174362896268399241/14145925568561759141318938104441097626017442116189453541149877150456502610322221959680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1651314854009/160000000000 : Rat)
theorem core_eq : coreData 212 = base := by
  unfold coreData; simp only [show 212<NP by decide,ite_true,FM06.Chunk0After24580Sum_212.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((617545163937+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,288193741470), (3,186449057429), (5,117195386548), (7,99865610367), (11,80450933919), (13,74269711680), (17,65334847458), (19,61961782383), (23,56583681187), (29,50704511977), (31,49133456100), (37,45209035452), (41,43082637944), (43,42132785383), (47,40416462399), (53,38210246288), (59,36348167075), (61,35786177212), (67,34258974627), (71,33346507870), (73,32918720590), (79,31731174328), (83,31011044606), (89,30021728148), (97,28844920463), (101,28307092375), (103,28053251999), (107,27558198079), (109,27322915282), (113,26869211006), (127,25444481338), (131,25078315096), (137,24559749787), (139,24395314571), (149,23613893715), (151,23465852199), (157,23042912742), (163,22638807483), (167,22385043640), (173,22013550718), (179,21663984957), (181,21552150242), (191,21009905333), (193,20907948139), (197,20706965756), (199,20607888043), (211,20041657131)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 29629 29885 617545163937 weights = [29640, 29670, 29700, 29760, 29820, 29880] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 29629≤q) (hi : q<29885) : sumDiv q (wList anchor) 0 ≤ 617545163937 ∨ Ankeny.Checker.checkGen q 212=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=617545163937) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q29640.fallback
    · exact Q29670.fallback
    · exact Q29700.fallback
    · exact Q29760.fallback
    · exact Q29820.fallback
    · exact Q29880.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 29885 30141 617545163937 weights = [29946, 29970, 29988, 30030, 30090] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 29885≤q) (hi : q<30141) : sumDiv q (wList anchor) 0 ≤ 617545163937 ∨ Ankeny.Checker.checkGen q 212=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=617545163937) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q29946.fallback
    · exact Q29970.fallback
    · exact Q29988.fallback
    · exact Q30030.fallback
    · exact Q30090.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 30141 30351 617545163937 weights = [30150, 30210, 30240, 30294, 30300, 30324] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 30141≤q) (hi : q<30351) : sumDiv q (wList anchor) 0 ≤ 617545163937 ∨ Ankeny.Checker.checkGen q 212=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=617545163937) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q30150.fallback
    · exact Q30210.fallback
    · exact Q30240.fallback
    · exact Q30294.fallback
    · exact Q30300.fallback
    · exact Q30324.fallback
theorem family (q : Nat) (lo : 29629≤q) (hi : q<30351) : sumDiv q (wList anchor) 0 ≤ 617545163937 ∨ Ankeny.Checker.checkGen q 212=true := by
  by_cases bound0 : q < 29885
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 30141
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨29629,29657,15211,15212⟩, ⟨29657,29685,15212,15214⟩, ⟨29685,29713,15214,15215⟩, ⟨29713,29742,15215,15216⟩, ⟨29742,29771,15216,15218⟩, ⟨29771,29800,15218,15219⟩, ⟨29800,29829,15219,15221⟩, ⟨29829,29858,15221,15222⟩, ⟨29858,29887,15222,15224⟩, ⟨29887,29916,15224,15225⟩, ⟨29916,29945,15225,15226⟩, ⟨29945,29974,15226,15228⟩, ⟨29974,30003,15228,15229⟩, ⟨30003,30032,15229,15231⟩, ⟨30032,30061,15231,15232⟩, ⟨30061,30090,15232,15234⟩, ⟨30090,30119,15234,15235⟩, ⟨30119,30148,15235,15236⟩, ⟨30148,30177,15236,15238⟩, ⟨30177,30206,15238,15239⟩, ⟨30206,30235,15239,15241⟩, ⟨30235,30264,15241,15242⟩, ⟨30264,30293,15242,15243⟩, ⟨30293,30322,15243,15245⟩, ⟨30322,30351,15245,15246⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 29629 30351) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After24580.N212
