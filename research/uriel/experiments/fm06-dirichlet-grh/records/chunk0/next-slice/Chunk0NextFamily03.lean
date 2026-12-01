import FamilyRows
import Chunk0NextLift03
namespace FM06.Chunk0NextSum_125
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 125 entries 0 31 = (98031729072050288470717/37641851520000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 125 entries 31 32 = (1150925728091717606295934137/2419243016842624000000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 125 entries 0 63 = (78260477498309719849089312220835597/25408701571090098162720000000000000 : Rat) := by
  rw [terms_split 125 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_31 : terms 125 entries 63 31 = (166132716591351763659529279/1167276346865280000000000000 : Rat) := by
  decide +kernel
theorem s_94_32 : terms 125 entries 94 32 = (81832522904965744693277829/1872499483893632000000000000 : Rat) := by
  decide +kernel
theorem s_63_63 : terms 125 entries 63 63 = (1588299197134496002564518034295263670033/8537985769790941277547476160000000000000 : Rat) := by
  rw [terms_split 125 entries 63 31 32, s_63_31, s_94_32]
  decide +kernel
theorem s_0_126 : terms 125 entries 0 126 = (1476132215673343670412616114159175453452193175371775940122161/451956525922566647524118694211007259478310418240000000000000 : Rat) := by
  rw [terms_split 125 entries 0 63 63, s_0_63, s_63_63]
  decide +kernel
theorem cesaro : cesLo 125 = (1476132215673343670412616114159175453452193175371775940122161/451956525922566647524118694211007259478310418240000000000000 : Rat) := by
  rw [ces_terms_cap 125 700 (by decide), primes_eq, entries_eq]
  exact s_0_126
end FM06.Chunk0NextSum_125
namespace FM06.Lower.C0.Chunk0Next.N125
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨125, (2930859/262144 : Rat), (11723437/1048576 : Rat), (12358814224749/2560000000000 : Rat), (772534193851/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1476132215673343670412616114159175453452193175371775940122161/451956525922566647524118694211007259478310418240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1270083904569/160000000000 : Rat)
theorem core_eq : coreData 125 = base := by
  unfold coreData; simp only [show 125<NP by decide,ite_true,FM06.Chunk0NextSum_125.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((401694082248+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,236919212129), (3,151077956437), (5,95617972660), (7,80967249794), (11,64552914036), (13,59327655118), (17,51776787796), (19,48927267758), (23,44385588762), (29,39424761571), (31,38099982483), (37,34793179260), (41,33003067229), (43,32203914945), (47,30760693027), (53,28907258071), (59,27344770458), (61,26873561642), (67,25594062816), (71,24830337389), (73,24472493233), (79,23479871257), (83,22878525548), (89,22053176203), (97,21072702682), (101,20625124862), (103,20413964915), (107,20002456622), (109,19806966593), (113,19430216797)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2716 2800 401694082248 weights = [2730, 2736, 2754, 2760, 2772, 2784, 2790] := by decide +kernel
theorem family (q : Nat) (lo : 2716≤q) (hi : q<2800) :
    sumDiv q (wList anchor) 0 ≤ 401694082248 ∨ Ankeny.Checker.checkGen q 125=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=401694082248) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2730.fallback
    · exact Q2736.fallback
    · exact Q2754.fallback
    · exact Q2760.fallback
    · exact Q2772.fallback
    · exact Q2784.fallback
    · exact Q2790.fallback
def rowData : List FM06.LowerRows.Row := [⟨2716,2718,11681,11682⟩, ⟨2718,2720,11682,11683⟩, ⟨2720,2722,11683,11684⟩, ⟨2722,2724,11684,11685⟩, ⟨2724,2726,11685,11686⟩, ⟨2726,2728,11686,11687⟩, ⟨2728,2730,11687,11688⟩, ⟨2730,2732,11688,11689⟩, ⟨2732,2734,11689,11690⟩, ⟨2734,2736,11690,11691⟩, ⟨2736,2738,11691,11692⟩, ⟨2738,2740,11692,11694⟩, ⟨2740,2742,11694,11695⟩, ⟨2742,2744,11695,11696⟩, ⟨2744,2746,11696,11697⟩, ⟨2746,2748,11697,11698⟩, ⟨2748,2750,11698,11699⟩, ⟨2750,2752,11699,11700⟩, ⟨2752,2754,11700,11701⟩, ⟨2754,2756,11701,11702⟩, ⟨2756,2758,11702,11703⟩, ⟨2758,2760,11703,11704⟩, ⟨2760,2762,11704,11705⟩, ⟨2762,2764,11705,11706⟩, ⟨2764,2766,11706,11707⟩, ⟨2766,2768,11707,11709⟩, ⟨2768,2770,11709,11710⟩, ⟨2770,2772,11710,11711⟩, ⟨2772,2774,11711,11712⟩, ⟨2774,2776,11712,11713⟩, ⟨2776,2778,11713,11714⟩, ⟨2778,2780,11714,11715⟩, ⟨2780,2782,11715,11716⟩, ⟨2782,2784,11716,11717⟩, ⟨2784,2786,11717,11718⟩, ⟨2786,2788,11718,11719⟩, ⟨2788,2790,11719,11720⟩, ⟨2790,2792,11720,11721⟩, ⟨2792,2794,11721,11722⟩, ⟨2794,2796,11722,11723⟩, ⟨2796,2798,11723,11724⟩, ⟨2798,2800,11724,11726⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2716 2800) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N125
namespace FM06.Chunk0NextSum_126
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 126 entries 0 31 = (19619955763097391527149/7528370304000000000000 : Rat) := by
  decide +kernel
theorem s_31_32 : terms 126 entries 31 32 = (554889566681830512237436183/1161236648084459520000000000 : Rat) := by
  decide +kernel
theorem s_0_63 : terms 126 entries 0 63 = (250751728066513297297172324361787399/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 126 entries 0 31 32, s_0_31, s_31_32]
  decide +kernel
theorem s_63_32 : terms 126 entries 63 32 = (37675665179489016946503977/261469901697822720000000000 : Rat) := by
  decide +kernel
theorem s_95_32 : terms 126 entries 95 32 = (11987854480491639286706511421/262149927745108480000000000000 : Rat) := by
  decide +kernel
theorem s_63_64 : terms 126 entries 63 64 = (2836202575058833069037190876786615770381/14941475097134147235708083280000000000000 : Rat) := by
  rw [terms_split 126 entries 63 32 32, s_63_32, s_95_32]
  decide +kernel
theorem s_0_127 : terms 126 entries 0 127 = (11836923273537526591385483441987398497943932643521567234311479/3615652207380533180192949553688058075826483345920000000000000 : Rat) := by
  rw [terms_split 126 entries 0 63 64, s_0_63, s_63_64]
  decide +kernel
theorem cesaro : cesLo 126 = (11836923273537526591385483441987398497943932643521567234311479/3615652207380533180192949553688058075826483345920000000000000 : Rat) := by
  rw [ces_terms_cap 126 700 (by decide), primes_eq, entries_eq]
  exact s_0_127
end FM06.Chunk0NextSum_126
namespace FM06.Lower.C0.Chunk0Next.N126
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨126, (2942559/262144 : Rat), (11770237/1048576 : Rat), (6189804320079/1280000000000 : Rat), (154766768963/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (11836923273537526591385483441987398497943932643521567234311479/3615652207380533180192949553688058075826483345920000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (637587102089/80000000000 : Rat)
theorem core_eq : coreData 126 = base := by
  unfold coreData; simp only [show 126<NP by decide,ite_true,FM06.Chunk0NextSum_126.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((404266518235+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,237619752723), (3,151566369469), (5,95913846499), (7,81227116984), (11,64772264277), (13,59534036984), (17,51964328427), (19,49107656540), (23,44554515445), (29,39581049582), (31,38252868545), (37,34937511901), (41,33142725574), (43,32341475337), (47,30894444331), (53,29036073800), (59,27469382964), (61,26996896841), (67,25713910064), (71,24948084784), (73,24589252241), (79,23593871011), (83,22990840917), (89,22163162628), (97,21179894104), (101,20731028689), (103,20519260469), (107,20106557721), (109,19910499031), (113,19532648158)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2800 2892 404266518235 weights = [2800, 2808, 2814, 2820, 2832, 2838, 2844, 2850, 2856, 2860, 2862, 2870, 2880, 2886] := by decide +kernel
theorem family (q : Nat) (lo : 2800≤q) (hi : q<2892) :
    sumDiv q (wList anchor) 0 ≤ 404266518235 ∨ Ankeny.Checker.checkGen q 126=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=404266518235) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2800.fallback
    · exact Q2808.fallback
    · exact Q2814.fallback
    · exact Q2820.fallback
    · exact Q2832.fallback
    · exact Q2838.fallback
    · exact Q2844.fallback
    · exact Q2850.fallback
    · exact Q2856.fallback
    · exact Q2860.fallback
    · exact Q2862.fallback
    · exact Q2870.fallback
    · exact Q2880.fallback
    · exact Q2886.fallback
def rowData : List FM06.LowerRows.Row := [⟨2800,2802,11726,11727⟩, ⟨2802,2804,11727,11728⟩, ⟨2804,2806,11728,11729⟩, ⟨2806,2808,11729,11730⟩, ⟨2808,2810,11730,11731⟩, ⟨2810,2812,11731,11732⟩, ⟨2812,2814,11732,11733⟩, ⟨2814,2816,11733,11734⟩, ⟨2816,2818,11734,11735⟩, ⟨2818,2820,11735,11736⟩, ⟨2820,2822,11736,11737⟩, ⟨2822,2824,11737,11738⟩, ⟨2824,2826,11738,11739⟩, ⟨2826,2828,11739,11740⟩, ⟨2828,2830,11740,11741⟩, ⟨2830,2832,11741,11742⟩, ⟨2832,2834,11742,11743⟩, ⟨2834,2836,11743,11744⟩, ⟨2836,2838,11744,11745⟩, ⟨2838,2840,11745,11746⟩, ⟨2840,2842,11746,11748⟩, ⟨2842,2844,11748,11749⟩, ⟨2844,2846,11749,11750⟩, ⟨2846,2848,11750,11751⟩, ⟨2848,2850,11751,11752⟩, ⟨2850,2852,11752,11753⟩, ⟨2852,2854,11753,11754⟩, ⟨2854,2856,11754,11755⟩, ⟨2856,2858,11755,11756⟩, ⟨2858,2860,11756,11757⟩, ⟨2860,2862,11757,11758⟩, ⟨2862,2864,11758,11759⟩, ⟨2864,2866,11759,11760⟩, ⟨2866,2868,11760,11761⟩, ⟨2868,2870,11761,11762⟩, ⟨2870,2872,11762,11763⟩, ⟨2872,2874,11763,11764⟩, ⟨2874,2876,11764,11765⟩, ⟨2876,2878,11765,11766⟩, ⟨2878,2880,11766,11767⟩, ⟨2880,2882,11767,11768⟩, ⟨2882,2884,11768,11769⟩, ⟨2884,2886,11769,11770⟩, ⟨2886,2888,11770,11771⟩, ⟨2888,2890,11771,11772⟩, ⟨2890,2892,11772,11773⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2800 2892) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N126
namespace FM06.Chunk0NextSum_127
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 127 entries 0 32 = (79778280345512009768802713/29639193886848000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 127 entries 32 32 = (78532183062953495287733541/198221847186460160000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 127 entries 0 64 = (62766229278420202715062403249677531/20326961256872078530176000000000000 : Rat) := by
  rw [terms_split 127 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 127 entries 64 32 = (86474135012024694429503257/592976384207562240000000000 : Rat) := by
  decide +kernel
theorem s_96_32 : terms 127 entries 96 32 = (3546585219301322696691247479/74314823267028520000000000000 : Rat) := by
  decide +kernel
theorem s_64_64 : terms 127 entries 64 64 = (209875771166659961620790731970364712180739/1084324192763449542248529472320000000000000 : Rat) := by
  rw [terms_split 127 entries 64 32 32, s_64_32, s_96_32]
  decide +kernel
theorem s_0_128 : terms 127 entries 0 128 = (376693112314528257654131428305412242007419462698914750731082927/114796957584331928471126148329595843907490846232960000000000000 : Rat) := by
  rw [terms_split 127 entries 0 64 64, s_0_64, s_64_64]
  decide +kernel
theorem cesaro : cesLo 127 = (376693112314528257654131428305412242007419462698914750731082927/114796957584331928471126148329595843907490846232960000000000000 : Rat) := by
  rw [ces_terms_cap 127 700 (by decide), primes_eq, entries_eq]
  exact s_0_128
end FM06.Chunk0NextSum_127
namespace FM06.Lower.C0.Chunk0Next.N127
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨127, (11816851/1048576 : Rat), (2954213/262144 : Rat), (12400403055567/2560000000000 : Rat), (775133495779/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (376693112314528257654131428305412242007419462698914750731082927/114796957584331928471126148329595843907490846232960000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (64007809977/8000000000 : Rat)
theorem core_eq : coreData 127 = base := by
  unfold coreData; simp only [show 127<NP by decide,ite_true,FM06.Chunk0NextSum_127.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((406870656865+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,238319778102), (3,152054812294), (5,96209572827), (7,81486920257), (11,64991641105), (13,59740473316), (17,52151962815), (19,49288153544), (23,44723572874), (29,39737492193), (31,38405915402), (37,35082020513), (41,33282567876), (43,32479223214), (47,31028389395), (53,29165091149), (59,27594203573), (61,27120442048), (67,25833972476), (71,25066050350), (73,24706230819), (79,23708094156), (83,23103381958), (89,22273377812), (97,21287317878), (101,20837166474), (103,20624790752), (107,20210894996), (109,20014268338), (113,19635317705), (127,18447201194)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2892 2982 406870656865 weights = [2898, 2904, 2910, 2926, 2928, 2940, 2952, 2958, 2964, 2970, 2976] := by decide +kernel
theorem family (q : Nat) (lo : 2892≤q) (hi : q<2982) :
    sumDiv q (wList anchor) 0 ≤ 406870656865 ∨ Ankeny.Checker.checkGen q 127=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=406870656865) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2898.fallback
    · exact Q2904.fallback
    · exact Q2910.fallback
    · exact Q2926.fallback
    · exact Q2928.fallback
    · exact Q2940.fallback
    · exact Q2952.fallback
    · exact Q2958.fallback
    · exact Q2964.fallback
    · exact Q2970.fallback
    · exact Q2976.fallback
def rowData : List FM06.LowerRows.Row := [⟨2892,2894,11773,11774⟩, ⟨2894,2896,11774,11775⟩, ⟨2896,2898,11775,11776⟩, ⟨2898,2900,11776,11777⟩, ⟨2900,2902,11777,11778⟩, ⟨2902,2904,11778,11779⟩, ⟨2904,2906,11779,11780⟩, ⟨2906,2908,11780,11781⟩, ⟨2908,2910,11781,11782⟩, ⟨2910,2912,11782,11783⟩, ⟨2912,2914,11783,11784⟩, ⟨2914,2916,11784,11786⟩, ⟨2916,2918,11786,11787⟩, ⟨2918,2920,11787,11788⟩, ⟨2920,2922,11788,11789⟩, ⟨2922,2924,11789,11790⟩, ⟨2924,2926,11790,11791⟩, ⟨2926,2928,11791,11792⟩, ⟨2928,2930,11792,11793⟩, ⟨2930,2932,11793,11794⟩, ⟨2932,2934,11794,11795⟩, ⟨2934,2936,11795,11796⟩, ⟨2936,2938,11796,11797⟩, ⟨2938,2940,11797,11798⟩, ⟨2940,2942,11798,11799⟩, ⟨2942,2944,11799,11800⟩, ⟨2944,2946,11800,11801⟩, ⟨2946,2948,11801,11802⟩, ⟨2948,2950,11802,11803⟩, ⟨2950,2952,11803,11804⟩, ⟨2952,2954,11804,11805⟩, ⟨2954,2956,11805,11806⟩, ⟨2956,2958,11806,11807⟩, ⟨2958,2960,11807,11808⟩, ⟨2960,2962,11808,11809⟩, ⟨2962,2964,11809,11810⟩, ⟨2964,2966,11810,11811⟩, ⟨2966,2968,11811,11812⟩, ⟨2968,2970,11812,11813⟩, ⟨2970,2972,11813,11814⟩, ⟨2972,2974,11814,11815⟩, ⟨2974,2976,11815,11816⟩, ⟨2976,2978,11816,11817⟩, ⟨2978,2980,11817,11818⟩, ⟨2980,2982,11818,11819⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2892 2982) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N127
