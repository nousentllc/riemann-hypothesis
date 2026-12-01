import FamilyRows
import Chunk0MidLift06
namespace FM06.Chunk0MidSum_82
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_20 : terms 82 entries 0 20 = (138194982134995820443/61701785600000000000 : Rat) := by
  decide +kernel
theorem s_20_21 : terms 82 entries 20 21 = (18347307970869978049349/48179725824000000000000 : Rat) := by
  decide +kernel
theorem s_0_41 : terms 82 entries 0 41 = (3711060409809673787827416367/1416146681144832000000000000 : Rat) := by
  rw [terms_split 82 entries 0 20 21, s_0_20, s_20_21]
  decide +kernel
theorem s_41_21 : terms 82 entries 41 21 = (16953956970328079933913/84367672775680000000000 : Rat) := by
  decide +kernel
theorem s_62_21 : terms 82 entries 62 21 = (791666031714676543727/25914893852160000000000 : Rat) := by
  decide +kernel
theorem s_41_42 : terms 82 entries 41 42 = (4822322941801307868952672997089/20830595317602098273280000000000 : Rat) := by
  rw [terms_split 82 entries 41 21 21, s_41_21, s_62_21]
  decide +kernel
theorem s_0_83 : terms 82 entries 0 83 = (465487401125767172999608957673341746268573/163212325038670166088271723008000000000000 : Rat) := by
  rw [terms_split 82 entries 0 41 42, s_0_41, s_41_42]
  decide +kernel
theorem cesaro : cesLo 82 = (465487401125767172999608957673341746268573/163212325038670166088271723008000000000000 : Rat) := by
  rw [ces_terms_cap 82 700 (by decide), primes_eq, entries_eq]
  exact s_0_83
end FM06.Chunk0MidSum_82
namespace FM06.Lower.C0.Chunk0Mid.N82
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨82, (9495259/1048576 : Rat), (2373815/262144 : Rat), (4512388143753/1024000000000 : Rat), (705168952217/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (465487401125767172999608957673341746268573/163212325038670166088271723008000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (515419911473/80000000000 : Rat)
theorem core_eq : coreData 82 = base := by
  unfold coreData; simp only [show 82<NP by decide,ite_true,FM06.Chunk0MidSum_82.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((283123275661+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,203364533307), (3,127611514277), (5,81425494654), (7,68494525026), (11,54021609270), (13,49419652456), (17,42776489073), (19,40272305705), (23,36285247466), (29,31937692452), (31,30778386458), (37,27888321734), (41,26326488131), (43,25629895562), (47,24373107668), (53,22761716411), (59,21405725781), (61,20997382871), (67,19889636476), (71,19229478961), (73,18920413414), (79,18064111399)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 604 628 283123275661 weights = [606, 610, 612, 616, 618, 620, 624] := by decide +kernel
theorem family (q : Nat) (lo : 604≤q) (hi : q<628) :
    sumDiv q (wList anchor) 0 ≤ 283123275661 ∨ Ankeny.Checker.checkGen q 82=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=283123275661) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q606.fallback
    · exact Q610.fallback
    · exact Q612.fallback
    · exact Q616.fallback
    · exact Q618.fallback
    · exact Q620.fallback
    · exact Q624.fallback
def rowData : List FM06.LowerRows.Row := [⟨604,605,9460,9462⟩, ⟨605,606,9462,9465⟩, ⟨606,607,9465,9467⟩, ⟨607,608,9467,9469⟩, ⟨608,609,9469,9472⟩, ⟨609,610,9472,9474⟩, ⟨610,611,9474,9477⟩, ⟨611,612,9477,9479⟩, ⟨612,613,9479,9481⟩, ⟨613,614,9481,9484⟩, ⟨614,615,9484,9486⟩, ⟨615,616,9486,9489⟩, ⟨616,617,9489,9491⟩, ⟨617,618,9491,9493⟩, ⟨618,619,9493,9496⟩, ⟨619,620,9496,9498⟩, ⟨620,621,9498,9501⟩, ⟨621,622,9501,9503⟩, ⟨622,623,9503,9505⟩, ⟨623,624,9505,9508⟩, ⟨624,625,9508,9510⟩, ⟨625,626,9510,9512⟩, ⟨626,627,9512,9515⟩, ⟨627,628,9515,9517⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 604 628) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N82
namespace FM06.Chunk0MidSum_83
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 83 entries 0 21 = (70028526636180497041/31227123200000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 83 entries 21 21 = (429015637816348173025873/999729310848000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 83 entries 0 42 = (78507619399950323139035096159/29385043633755264000000000000 : Rat) := by
  rw [terms_split 83 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 83 entries 42 21 = (13565859868964923883907/85396546833920000000000 : Rat) := by
  decide +kernel
theorem s_63_21 : terms 83 entries 63 21 = (3496929281725428626293/104923716572160000000000 : Rat) := by
  decide +kernel
theorem s_42_42 : terms 83 entries 42 42 = (8104320976706923295628117054991/42169253935633516016640000000000 : Rat) := by
  rw [terms_split 83 entries 42 21 21, s_42_21, s_63_21]
  decide +kernel
theorem s_0_84 : terms 83 entries 0 84 = (198828436731359834243603372869459295905638893/69426442763324321899798584174528000000000000 : Rat) := by
  rw [terms_split 83 entries 0 42 42, s_0_42, s_42_42]
  decide +kernel
theorem cesaro : cesLo 83 = (198828436731359834243603372869459295905638893/69426442763324321899798584174528000000000000 : Rat) := by
  rw [ces_terms_cap 83 700 (by decide), primes_eq, entries_eq]
  exact s_0_84
end FM06.Chunk0MidSum_83
namespace FM06.Lower.C0.Chunk0Mid.N83
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨83, (4776491/524288 : Rat), (9552983/1048576 : Rat), (353505061953/80000000000 : Rat), (707118428663/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (198828436731359834243603372869459295905638893/69426442763324321899798584174528000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (129640183659/20000000000 : Rat)
theorem core_eq : coreData 83 = base := by
  unfold coreData; simp only [show 83<NP by decide,ite_true,FM06.Chunk0MidSum_83.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((285982821332+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,204249503857), (3,128234310672), (5,81800783989), (7,68824843783), (11,54300939187), (13,49682544682), (17,43015368092), (19,40502021211), (23,36500205425), (29,32136271948), (31,30972532776), (37,28071279032), (41,26503297646), (43,25803939487), (47,24542116492), (53,22924171823), (59,21562577481), (61,21152524641), (67,20040103742), (71,19377121692), (73,19066724812), (79,18206697149), (83,17686378575)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 628 653 285982821332 weights = [630, 636, 638, 640, 642, 644, 646, 648, 650] := by decide +kernel
theorem family (q : Nat) (lo : 628≤q) (hi : q<653) :
    sumDiv q (wList anchor) 0 ≤ 285982821332 ∨ Ankeny.Checker.checkGen q 83=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=285982821332) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q630.fallback
    · exact Q636.fallback
    · exact Q638.fallback
    · exact Q640.fallback
    · exact Q642.fallback
    · exact Q644.fallback
    · exact Q646.fallback
    · exact Q648.fallback
    · exact Q650.fallback
def rowData : List FM06.LowerRows.Row := [⟨628,629,9517,9520⟩, ⟨629,630,9520,9522⟩, ⟨630,631,9522,9524⟩, ⟨631,632,9524,9527⟩, ⟨632,633,9527,9529⟩, ⟨633,634,9529,9531⟩, ⟨634,635,9531,9534⟩, ⟨635,636,9534,9536⟩, ⟨636,637,9536,9538⟩, ⟨637,638,9538,9541⟩, ⟨638,639,9541,9543⟩, ⟨639,640,9543,9545⟩, ⟨640,641,9545,9547⟩, ⟨641,642,9547,9550⟩, ⟨642,643,9550,9552⟩, ⟨643,644,9552,9554⟩, ⟨644,645,9554,9557⟩, ⟨645,646,9557,9559⟩, ⟨646,647,9559,9561⟩, ⟨647,648,9561,9564⟩, ⟨648,649,9564,9566⟩, ⟨649,650,9566,9568⟩, ⟨650,651,9568,9570⟩, ⟨651,652,9570,9573⟩, ⟨652,653,9573,9575⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 628 653) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N83
namespace FM06.Chunk0MidSum_84
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_21 : terms 84 entries 0 21 = (6758053543320293701/3009843200000000000 : Rat) := by
  decide +kernel
theorem s_21_21 : terms 84 entries 21 21 = (291455218457848235177011/674516161536000000000000 : Rat) := by
  decide +kernel
theorem s_0_42 : terms 84 entries 0 42 = (1083316893111255858795082637/404613337469952000000000000 : Rat) := by
  rw [terms_split 84 entries 0 21 21, s_0_21, s_21_21]
  decide +kernel
theorem s_42_21 : terms 84 entries 42 21 = (1333187421487358344483/8230992465920000000000 : Rat) := by
  decide +kernel
theorem s_63_22 : terms 84 entries 63 22 = (53873856998540329706951/1468932032010240000000000 : Rat) := by
  decide +kernel
theorem s_42_43 : terms 84 entries 42 43 = (33507212878919566304754271363813/168677015742534064066560000000000 : Rat) := by
  rw [terms_split 84 entries 42 21 22, s_42_21, s_63_22]
  decide +kernel
theorem s_0_85 : terms 84 entries 0 85 = (3194793715262633477550609016820709585592368413/1110823084213189150396777346792448000000000000 : Rat) := by
  rw [terms_split 84 entries 0 42 43, s_0_42, s_42_43]
  decide +kernel
theorem cesaro : cesLo 84 = (3194793715262633477550609016820709585592368413/1110823084213189150396777346792448000000000000 : Rat) := by
  rw [ces_terms_cap 84 700 (by decide), primes_eq, entries_eq]
  exact s_0_85
end FM06.Chunk0MidSum_84
namespace FM06.Lower.C0.Chunk0Mid.N84
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨84, (9610357/1048576 : Rat), (4805179/524288 : Rat), (9073296590127/2048000000000 : Rat), (354479800431/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3194793715262633477550609016820709585592368413/1110823084213189150396777346792448000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (521701557799/80000000000 : Rat)
theorem core_eq : coreData 84 = base := by
  unfold coreData; simp only [show 84<NP by decide,ite_true,FM06.Chunk0MidSum_84.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((288893509598+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,205107695473), (3,128834700697), (5,82164077630), (7,69144061165), (11,54570263807), (13,49935809826), (17,43245200173), (19,40722921282), (23,36706735615), (29,32326875847), (31,31158830938), (37,28246718572), (41,26672777689), (43,25970739914), (47,24704041140), (53,23079756313), (59,21712745163), (61,21301040829), (67,20184106205), (71,19518398824), (73,19206717735), (79,18343098077), (83,17820582485)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 653 679 288893509598 weights = [654, 658, 660, 666, 670, 672, 678] := by decide +kernel
theorem family (q : Nat) (lo : 653≤q) (hi : q<679) :
    sumDiv q (wList anchor) 0 ≤ 288893509598 ∨ Ankeny.Checker.checkGen q 84=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=288893509598) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q654.fallback
    · exact Q658.fallback
    · exact Q660.fallback
    · exact Q666.fallback
    · exact Q670.fallback
    · exact Q672.fallback
    · exact Q678.fallback
def rowData : List FM06.LowerRows.Row := [⟨653,654,9575,9577⟩, ⟨654,655,9577,9579⟩, ⟨655,656,9579,9582⟩, ⟨656,657,9582,9584⟩, ⟨657,658,9584,9586⟩, ⟨658,659,9586,9588⟩, ⟨659,660,9588,9591⟩, ⟨660,661,9591,9593⟩, ⟨661,662,9593,9595⟩, ⟨662,663,9595,9597⟩, ⟨663,664,9597,9600⟩, ⟨664,665,9600,9602⟩, ⟨665,666,9602,9604⟩, ⟨666,667,9604,9606⟩, ⟨667,668,9606,9608⟩, ⟨668,669,9608,9611⟩, ⟨669,670,9611,9613⟩, ⟨670,671,9613,9615⟩, ⟨671,672,9615,9617⟩, ⟨672,673,9617,9619⟩, ⟨673,674,9619,9622⟩, ⟨674,675,9622,9624⟩, ⟨675,676,9624,9626⟩, ⟨676,677,9626,9628⟩, ⟨677,678,9628,9630⟩, ⟨678,679,9630,9633⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 653 679) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N84
