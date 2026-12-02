import FamilyRows
import Chunk0After49169Lift04
namespace FM06.Chunk0After49169Sum_245
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 245 entries 0 30 = (143123918533798619717423/52698592128000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 245 entries 30 31 = (4402848725084361596977089/7931944317516800000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 245 entries 0 61 = (38927970158738581603575043514737/11901031180838453472000000000000 : Rat) := by
  rw [terms_split 245 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_31 : terms 245 entries 61 31 = (1204067543434631992769640809/3987416000891796480000000000 : Rat) := by
  decide +kernel
theorem s_92_31 : terms 245 entries 92 31 = (596297416990816380227021133/3670098988431518720000000000 : Rat) := by
  decide +kernel
theorem s_61_62 : terms 245 entries 61 62 = (94820492954273097531215803427741810770849/204160315727240987828715249937920000000000 : Rat) := by
  rw [terms_split 245 entries 61 31 31, s_61_31, s_92_31]
  decide +kernel
theorem s_0_123 : terms 245 entries 0 123 = (337649119101933084625570067184146356879340783704517049043633/90391305184513329504823738842201451895662083648000000000000 : Rat) := by
  rw [terms_split 245 entries 0 61 62, s_0_61, s_61_62]
  decide +kernel
theorem s_123_30 : terms 245 entries 123 30 = (22727125630989577326562618323/223537121264858240000000000000 : Rat) := by
  decide +kernel
theorem s_153_31 : terms 245 entries 153 31 = (888690270134121694815760473/14676688881688870400000000000 : Rat) := by
  decide +kernel
theorem s_123_61 : terms 245 entries 123 61 = (121222261466600234847741683312440498408473/747263297720636318601904346240000000000000 : Rat) := by
  rw [terms_split 245 entries 123 30 31, s_123_30, s_153_31]
  decide +kernel
theorem s_184_31 : terms 245 entries 184 31 = (1224689901004273704219081/47812174125027200000000000 : Rat) := by
  decide +kernel
theorem s_215_31 : terms 245 entries 215 31 = (5719114172188636061606030593/752729326574414515200000000000 : Rat) := by
  decide +kernel
theorem s_184_62 : terms 245 entries 184 62 = (53361753887813713566129614427231531132217/1606679715678141553944316217625600000000000 : Rat) := by
  rw [terms_split 245 entries 184 31 31, s_184_31, s_215_31]
  decide +kernel
theorem s_123_123 : terms 245 entries 123 123 = (163672313594714886791853891515432658309638904703245147188736607350583/837481014731098217014357838722814351273458728288620489040000000000000 : Rat) := by
  rw [terms_split 245 entries 123 61 62, s_123_61, s_184_62]
  decide +kernel
theorem s_0_246 : terms 245 entries 0 246 = (3244039779968424050163782789317613135320455967593297213414538535720102892223636151744233022345670000251020662893/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat) := by
  rw [terms_split 245 entries 0 123 123, s_0_123, s_123_123]
  decide +kernel
theorem cesaro : cesLo 245 = (3244039779968424050163782789317613135320455967593297213414538535720102892223636151744233022345670000251020662893/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat) := by
  rw [ces_terms_cap 245 700 (by decide), primes_eq, entries_eq]
  exact s_0_246
end FM06.Chunk0After49169Sum_245
namespace FM06.Lower.C0.Chunk0After49169.N245
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨245, (8206405/524288 : Rat), (16412811/1048576 : Rat), (56332071342981/10240000000000 : Rat), (13754639369/2500000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3244039779968424050163782789317613135320455967593297213414538535720102892223636151744233022345670000251020662893/825276927315482757110307405506847651799172970003098723667929014728922815608267933417666420079704640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (887336695671/80000000000 : Rat)
theorem core_eq : coreData 245 = base := by
  unfold coreData; simp only [show 245<NP by decide,ite_true,FM06.Chunk0After49169Sum_245.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((694091518265+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,304241631715), (3,197402499045), (5,123924734151), (7,105743030330), (11,85378649968), (13,78896181578), (17,69526702039), (19,65989788375), (23,60350748172), (29,54186316695), (31,52539047647), (37,48423999932), (41,46194198061), (43,45198080971), (47,43398080203), (53,41084118563), (59,39130808401), (61,38541257818), (67,36938915405), (71,35981452174), (73,35532528129), (79,34286183792), (83,33530290479), (89,32491694669), (97,31256024507), (101,30691202610), (103,30424581766), (107,29904596849), (109,29657433543), (113,29180784734), (127,27683630715), (131,27298746884), (137,26753590086), (139,26580699952), (149,25758973071), (151,25603268653), (157,25158378599), (163,24733230218), (167,24466209416), (173,24075258012), (179,23707315713), (181,23589588135), (191,23018675887), (193,22911309822), (197,22699647470), (199,22595295877), (211,21998806971), (223,21449120624), (227,21276334995), (229,21190950992), (233,21025605440), (239,20780476935), (241,20702265398)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 64090 64346 694091518265 weights = [64170, 64218, 64260] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 64090≤q) (hi : q<64346) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q64170.fallback
    · exact Q64218.fallback
    · exact Q64260.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 64346 64602 694091518265 weights = [64350, 64380, 64410, 64428, 64470, 64554] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 64346≤q) (hi : q<64602) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q64350.fallback
    · exact Q64380.fallback
    · exact Q64410.fallback
    · exact Q64428.fallback
    · exact Q64470.fallback
    · exact Q64554.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 64602 64858 694091518265 weights = [64680, 64722, 64740, 64770] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 64602≤q) (hi : q<64858) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q64680.fallback
    · exact Q64722.fallback
    · exact Q64740.fallback
    · exact Q64770.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 64858 65114 694091518265 weights = [64860, 64890, 64974, 65010, 65076, 65100] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 64858≤q) (hi : q<65114) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q64860.fallback
    · exact Q64890.fallback
    · exact Q64974.fallback
    · exact Q65010.fallback
    · exact Q65076.fallback
    · exact Q65100.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 65114 65370 694091518265 weights = [65130, 65142, 65190, 65208, 65280, 65310, 65340] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 65114≤q) (hi : q<65370) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q65130.fallback
    · exact Q65142.fallback
    · exact Q65190.fallback
    · exact Q65208.fallback
    · exact Q65280.fallback
    · exact Q65310.fallback
    · exact Q65340.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 65370 65595 694091518265 weights = [65436, 65490, 65520, 65550] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 65370≤q) (hi : q<65595) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=694091518265) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q65436.fallback
    · exact Q65490.fallback
    · exact Q65520.fallback
    · exact Q65550.fallback
theorem family (q : Nat) (lo : 64090≤q) (hi : q<65595) : sumDiv q (wList anchor) 0 ≤ 694091518265 ∨ Ankeny.Checker.checkGen q 245=true := by
  by_cases bound0 : q < 64346
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 64602
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 64858
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 65114
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 65370
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨64090,64152,16351,16352⟩, ⟨64152,64214,16352,16353⟩, ⟨64214,64276,16353,16355⟩, ⟨64276,64338,16355,16356⟩, ⟨64338,64400,16356,16358⟩, ⟨64400,64462,16358,16359⟩, ⟨64462,64524,16359,16361⟩, ⟨64524,64587,16361,16362⟩, ⟨64587,64650,16362,16363⟩, ⟨64650,64713,16363,16365⟩, ⟨64713,64776,16365,16366⟩, ⟨64776,64839,16366,16368⟩, ⟨64839,64902,16368,16369⟩, ⟨64902,64965,16369,16371⟩, ⟨64965,65028,16371,16372⟩, ⟨65028,65091,16372,16373⟩, ⟨65091,65154,16373,16375⟩, ⟨65154,65217,16375,16376⟩, ⟨65217,65280,16376,16378⟩, ⟨65280,65343,16378,16379⟩, ⟨65343,65406,16379,16381⟩, ⟨65406,65469,16381,16382⟩, ⟨65469,65532,16382,16383⟩, ⟨65532,65595,16383,16385⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 64090 65595) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N245
