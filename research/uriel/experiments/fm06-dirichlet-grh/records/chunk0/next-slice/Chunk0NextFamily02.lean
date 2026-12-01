import FamilyRows
import Chunk0NextLift02
namespace FM06.Chunk0NextSum_122
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 122 entries 0 30 = (1193414814377107424904689/459230588544000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 122 entries 30 31 = (84290000178985660887177267/193539441347409920000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 122 entries 0 61 = (123353969765825220375038397048659087/40653922513744157060352000000000000 : Rat) := by
  rw [terms_split 122 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_31 : terms 122 entries 61 31 = (12143569921824230262200113/71203857158782080000000000 : Rat) := by
  decide +kernel
theorem s_92_31 : terms 122 entries 92 31 = (168385987677781930676109/4461815176465295000000000 : Rat) := by
  decide +kernel
theorem s_61_62 : terms 122 entries 61 62 = (216957693074793608493627186372939943951/1041634263914494835860792091520000000000 : Rat) := by
  rw [terms_split 122 entries 61 31 31, s_61_31, s_92_31]
  decide +kernel
theorem s_0_123 : terms 122 entries 0 123 = (1172386464660002997081694139797572936354966813728248902958627/361565220738053318019294955368805807582648334592000000000000 : Rat) := by
  rw [terms_split 122 entries 0 61 62, s_0_61, s_61_62]
  decide +kernel
theorem cesaro : cesLo 122 = (1172386464660002997081694139797572936354966813728248902958627/361565220738053318019294955368805807582648334592000000000000 : Rat) := by
  rw [ces_terms_cap 122 700 (by decide), primes_eq, entries_eq]
  exact s_0_123
end FM06.Chunk0NextSum_122
namespace FM06.Lower.C0.Chunk0Next.N122
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨122, (2895475/262144 : Rat), (11581901/1048576 : Rat), (49192655385891/10240000000000 : Rat), (384371772603/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1172386464660002997081694139797572936354966813728248902958627/361565220738053318019294955368805807582648334592000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1254921309989/160000000000 : Rat)
theorem core_eq : coreData 122 = base := by
  unfold coreData; simp only [show 122<NP by decide,ite_true,FM06.Chunk0NextSum_122.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((393787301536+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,234842973581), (3,149637940716), (5,94742464775), (7,80199508572), (11,63906321604), (13,58719803402), (17,51225180940), (19,48396995875), (23,43889488233), (29,38966307818), (31,37651654627), (37,34370297652), (41,32594081475), (43,31801164114), (47,30369258256), (53,28530477045), (59,26980461921), (61,26513041201), (67,25243884977), (71,24486382971), (73,24131467577), (79,23147019017), (83,22550661068), (89,21732205908), (97,20760002568), (101,20316233024), (103,20106872516), (107,19698895578), (109,19505086920), (113,19131591925)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2468 2548 393787301536 weights = [2470, 2472, 2478, 2484, 2490, 2496, 2508, 2520, 2530, 2538, 2544] := by decide +kernel
theorem family (q : Nat) (lo : 2468≤q) (hi : q<2548) :
    sumDiv q (wList anchor) 0 ≤ 393787301536 ∨ Ankeny.Checker.checkGen q 122=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=393787301536) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2470.fallback
    · exact Q2472.fallback
    · exact Q2478.fallback
    · exact Q2484.fallback
    · exact Q2490.fallback
    · exact Q2496.fallback
    · exact Q2508.fallback
    · exact Q2520.fallback
    · exact Q2530.fallback
    · exact Q2538.fallback
    · exact Q2544.fallback
def rowData : List FM06.LowerRows.Row := [⟨2468,2470,11539,11540⟩, ⟨2470,2472,11540,11541⟩, ⟨2472,2474,11541,11543⟩, ⟨2474,2476,11543,11544⟩, ⟨2476,2478,11544,11545⟩, ⟨2478,2480,11545,11546⟩, ⟨2480,2482,11546,11547⟩, ⟨2482,2484,11547,11549⟩, ⟨2484,2486,11549,11550⟩, ⟨2486,2488,11550,11551⟩, ⟨2488,2490,11551,11552⟩, ⟨2490,2492,11552,11553⟩, ⟨2492,2494,11553,11555⟩, ⟨2494,2496,11555,11556⟩, ⟨2496,2498,11556,11557⟩, ⟨2498,2500,11557,11558⟩, ⟨2500,2502,11558,11559⟩, ⟨2502,2504,11559,11560⟩, ⟨2504,2506,11560,11562⟩, ⟨2506,2508,11562,11563⟩, ⟨2508,2510,11563,11564⟩, ⟨2510,2512,11564,11565⟩, ⟨2512,2514,11565,11566⟩, ⟨2514,2516,11566,11568⟩, ⟨2516,2518,11568,11569⟩, ⟨2518,2520,11569,11570⟩, ⟨2520,2522,11570,11571⟩, ⟨2522,2524,11571,11572⟩, ⟨2524,2526,11572,11573⟩, ⟨2526,2528,11573,11575⟩, ⟨2528,2530,11575,11576⟩, ⟨2530,2532,11576,11577⟩, ⟨2532,2534,11577,11578⟩, ⟨2534,2536,11578,11579⟩, ⟨2536,2538,11579,11580⟩, ⟨2538,2540,11580,11582⟩, ⟨2540,2542,11582,11583⟩, ⟨2542,2544,11583,11584⟩, ⟨2544,2546,11584,11585⟩, ⟨2546,2548,11585,11586⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2468 2548) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N122
namespace FM06.Chunk0NextSum_123
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 123 entries 0 31 = (802716942701076323487409/308663182464000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 123 entries 31 31 = (11404888254181551498887911/24192430168426240000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 123 entries 0 62 = (62445401474004701016300302694781081/20326961256872078530176000000000000 : Rat) := by
  rw [terms_split 123 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 123 entries 62 31 = (13276430263221178205004337/95716660442952960000000000 : Rat) := by
  decide +kernel
theorem s_93_31 : terms 123 entries 93 31 = (122096846672558167946192401/3070899153585556480000000000 : Rat) := by
  decide +kernel
theorem s_62_62 : terms 123 entries 62 62 = (999567089788035901393131345862144125589/5600918664982857478071144360960000000000 : Rat) := by
  rw [terms_split 123 entries 62 31 31, s_62_31, s_93_31]
  decide +kernel
theorem s_0_124 : terms 123 entries 0 124 = (9181815695807399608934514344650350224759299205768765378009/2824728287016041547025741838818795371739440114000000000000 : Rat) := by
  rw [terms_split 123 entries 0 62 62, s_0_62, s_62_62]
  decide +kernel
theorem cesaro : cesLo 123 = (9181815695807399608934514344650350224759299205768765378009/2824728287016041547025741838818795371739440114000000000000 : Rat) := by
  rw [ces_terms_cap 123 700 (by decide), primes_eq, entries_eq]
  exact s_0_124
end FM06.Chunk0NextSum_123
namespace FM06.Lower.C0.Chunk0Next.N123
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨123, (5814635/524288 : Rat), (11629271/1048576 : Rat), (49275833047527/10240000000000 : Rat), (77004319617/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (9181815695807399608934514344650350224759299205768765378009/2824728287016041547025741838818795371739440114000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (630005804799/80000000000 : Rat)
theorem core_eq : coreData 123 = base := by
  unfold coreData; simp only [show 123<NP by decide,ite_true,FM06.Chunk0NextSum_123.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((396424703612+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,235545163365), (3,150126336302), (5,95038828377), (7,80459610163), (11,64125629777), (13,58926058029), (17,51412474308), (19,48577093203), (23,44058054657), (29,39122162698), (31,37804088639), (37,34514131881), (41,32733217008), (43,31938190923), (47,30502456809), (53,28658716011), (59,27104477857), (61,26635774010), (67,25363114088), (71,24603503040), (73,24247594987), (79,23260375499), (83,22662326196), (89,21841532664), (97,20866523344), (101,20421461299), (103,20211490165), (107,19802314355), (109,19607934919), (113,19233334819)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2548 2630 396424703612 weights = [2550, 2556, 2562, 2568, 2574, 2580, 2590, 2604, 2610, 2616, 2618, 2622, 2628] := by decide +kernel
theorem family (q : Nat) (lo : 2548≤q) (hi : q<2630) :
    sumDiv q (wList anchor) 0 ≤ 396424703612 ∨ Ankeny.Checker.checkGen q 123=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=396424703612) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2550.fallback
    · exact Q2556.fallback
    · exact Q2562.fallback
    · exact Q2568.fallback
    · exact Q2574.fallback
    · exact Q2580.fallback
    · exact Q2590.fallback
    · exact Q2604.fallback
    · exact Q2610.fallback
    · exact Q2616.fallback
    · exact Q2618.fallback
    · exact Q2622.fallback
    · exact Q2628.fallback
def rowData : List FM06.LowerRows.Row := [⟨2548,2550,11586,11587⟩, ⟨2550,2552,11587,11589⟩, ⟨2552,2554,11589,11590⟩, ⟨2554,2556,11590,11591⟩, ⟨2556,2558,11591,11592⟩, ⟨2558,2560,11592,11593⟩, ⟨2560,2562,11593,11594⟩, ⟨2562,2564,11594,11595⟩, ⟨2564,2566,11595,11597⟩, ⟨2566,2568,11597,11598⟩, ⟨2568,2570,11598,11599⟩, ⟨2570,2572,11599,11600⟩, ⟨2572,2574,11600,11601⟩, ⟨2574,2576,11601,11602⟩, ⟨2576,2578,11602,11604⟩, ⟨2578,2580,11604,11605⟩, ⟨2580,2582,11605,11606⟩, ⟨2582,2584,11606,11607⟩, ⟨2584,2586,11607,11608⟩, ⟨2586,2588,11608,11609⟩, ⟨2588,2590,11609,11610⟩, ⟨2590,2592,11610,11612⟩, ⟨2592,2594,11612,11613⟩, ⟨2594,2596,11613,11614⟩, ⟨2596,2598,11614,11615⟩, ⟨2598,2600,11615,11616⟩, ⟨2600,2602,11616,11617⟩, ⟨2602,2604,11617,11618⟩, ⟨2604,2606,11618,11619⟩, ⟨2606,2608,11619,11621⟩, ⟨2608,2610,11621,11622⟩, ⟨2610,2612,11622,11623⟩, ⟨2612,2614,11623,11624⟩, ⟨2614,2616,11624,11625⟩, ⟨2616,2618,11625,11626⟩, ⟨2618,2620,11626,11627⟩, ⟨2620,2622,11627,11629⟩, ⟨2622,2624,11629,11630⟩, ⟨2624,2626,11630,11631⟩, ⟨2626,2628,11631,11632⟩, ⟨2628,2630,11632,11633⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2548 2630) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N123
namespace FM06.Chunk0NextSum_124
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_31 : terms 124 entries 0 31 = (607368006863060772778769/233379479424000000000000 : Rat) := by
  decide +kernel
theorem s_31_31 : terms 124 entries 31 31 = (366639795532771334481694287/774157765389639680000000000 : Rat) := by
  decide +kernel
theorem s_0_62 : terms 124 entries 0 62 = (500220391326888716448834466243278473/162615690054976628241408000000000000 : Rat) := by
  rw [terms_split 124 entries 0 31 31, s_0_31, s_31_31]
  decide +kernel
theorem s_62_31 : terms 124 entries 62 31 = (325449879750005902119581323/2315876272180715520000000000 : Rat) := by
  decide +kernel
theorem s_93_32 : terms 124 entries 93 32 = (193863288635625806826241587/4643798720056207360000000000 : Rat) := by
  decide +kernel
theorem s_62_63 : terms 124 entries 62 63 = (6175299663633099709308430106176959716833/33878727534530454989308385402880000000000 : Rat) := by
  rw [terms_split 124 entries 62 31 32, s_62_31, s_93_32]
  decide +kernel
theorem s_0_125 : terms 124 entries 0 125 = (2356223611952629568421988752081392413579271969619363194545079/723130441476106636038589910737611615165296669184000000000000 : Rat) := by
  rw [terms_split 124 entries 0 62 63, s_0_62, s_62_63]
  decide +kernel
theorem cesaro : cesLo 124 = (2356223611952629568421988752081392413579271969619363194545079/723130441476106636038589910737611615165296669184000000000000 : Rat) := by
  rw [ces_terms_cap 124 700 (by decide), primes_eq, entries_eq]
  exact s_0_125
end FM06.Chunk0NextSum_124
namespace FM06.Lower.C0.Chunk0Next.N124
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨124, (364889/32768 : Rat), (11676449/1048576 : Rat), (49359010709163/10240000000000 : Rat), (385671423567/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2356223611952629568421988752081392413579271969619363194545079/723130441476106636038589910737611615165296669184000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (632605106727/80000000000 : Rat)
theorem core_eq : coreData 124 = base := by
  unfold coreData; simp only [show 124<NP by decide,ite_true,FM06.Chunk0NextSum_124.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((398977223639+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,236246812282), (3,150614750646), (5,95335033633), (7,80719639104), (11,64344958078), (13,59132361366), (17,51599856664), (19,48757294350), (23,44226747989), (29,39278168940), (31,37956680362), (37,34658139380), (41,32872534000), (43,32075402804), (47,30635846867), (53,28787154541), (59,27228700004), (61,26758714983), (67,25482556647), (71,24720839642), (73,24363940363), (79,23373953865), (83,22774215546), (89,21951086806), (97,20973275190), (101,20526922289), (103,20316341320), (107,19905968120), (109,19711018616), (113,19335314763)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2630 2716 398977223639 weights = [2640, 2646, 2652, 2660, 2664, 2670, 2688, 2700, 2706, 2712] := by decide +kernel
theorem family (q : Nat) (lo : 2630≤q) (hi : q<2716) :
    sumDiv q (wList anchor) 0 ≤ 398977223639 ∨ Ankeny.Checker.checkGen q 124=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=398977223639) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2640.fallback
    · exact Q2646.fallback
    · exact Q2652.fallback
    · exact Q2660.fallback
    · exact Q2664.fallback
    · exact Q2670.fallback
    · exact Q2688.fallback
    · exact Q2700.fallback
    · exact Q2706.fallback
    · exact Q2712.fallback
def rowData : List FM06.LowerRows.Row := [⟨2630,2632,11633,11634⟩, ⟨2632,2634,11634,11635⟩, ⟨2634,2636,11635,11636⟩, ⟨2636,2638,11636,11637⟩, ⟨2638,2640,11637,11639⟩, ⟨2640,2642,11639,11640⟩, ⟨2642,2644,11640,11641⟩, ⟨2644,2646,11641,11642⟩, ⟨2646,2648,11642,11643⟩, ⟨2648,2650,11643,11644⟩, ⟨2650,2652,11644,11645⟩, ⟨2652,2654,11645,11646⟩, ⟨2654,2656,11646,11648⟩, ⟨2656,2658,11648,11649⟩, ⟨2658,2660,11649,11650⟩, ⟨2660,2662,11650,11651⟩, ⟨2662,2664,11651,11652⟩, ⟨2664,2666,11652,11653⟩, ⟨2666,2668,11653,11654⟩, ⟨2668,2670,11654,11655⟩, ⟨2670,2672,11655,11656⟩, ⟨2672,2674,11656,11658⟩, ⟨2674,2676,11658,11659⟩, ⟨2676,2678,11659,11660⟩, ⟨2678,2680,11660,11661⟩, ⟨2680,2682,11661,11662⟩, ⟨2682,2684,11662,11663⟩, ⟨2684,2686,11663,11664⟩, ⟨2686,2688,11664,11665⟩, ⟨2688,2690,11665,11666⟩, ⟨2690,2692,11666,11667⟩, ⟨2692,2694,11667,11669⟩, ⟨2694,2696,11669,11670⟩, ⟨2696,2698,11670,11671⟩, ⟨2698,2700,11671,11672⟩, ⟨2700,2702,11672,11673⟩, ⟨2702,2704,11673,11674⟩, ⟨2704,2706,11674,11675⟩, ⟨2706,2708,11675,11676⟩, ⟨2708,2710,11676,11677⟩, ⟨2710,2712,11677,11678⟩, ⟨2712,2714,11678,11679⟩, ⟨2714,2716,11679,11681⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2630 2716) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N124
