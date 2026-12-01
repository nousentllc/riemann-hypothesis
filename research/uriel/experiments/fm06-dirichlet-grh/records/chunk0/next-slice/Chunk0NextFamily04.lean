import FamilyRows
import Chunk0NextLift04
namespace FM06.Chunk0NextSum_128
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 128 entries 0 32 = (160930178716392773366488739/59745146732544000000000000 : Rat) := by
  decide +kernel
theorem s_32_32 : terms 128 entries 32 32 = (31806373011559353040874349/79913059653124096000000000 : Rat) := by
  decide +kernel
theorem s_0_64 : terms 128 entries 0 64 = (16087885605247125249529844416043579611/5203702081759252103725056000000000000 : Rat) := by
  rw [terms_split 128 entries 0 32 32, s_0_32, s_32_32]
  decide +kernel
theorem s_64_32 : terms 128 entries 64 32 = (352712093480796402917490263/2390581958380093440000000000 : Rat) := by
  decide +kernel
theorem s_96_16 : terms 128 entries 96 16 = (669486287127320351527791/15425900816629760000000000 : Rat) := by
  decide +kernel
theorem s_112_17 : terms 128 entries 112 17 = (85160271091124249649/12931973120000000000000 : Rat) := by
  decide +kernel
theorem s_96_33 : terms 128 entries 96 33 = (15215229133160543989450969491609/304393516101748817920000000000000 : Rat) := by
  rw [terms_split 128 entries 96 16 17, s_96_16, s_112_17]
  decide +kernel
theorem s_64_65 : terms 128 entries 64 65 = (27415566742817138462491060351724249276958967/138793496673721541407811772456960000000000000 : Rat) := by
  rw [terms_split 128 entries 64 32 33, s_64_32, s_96_33]
  decide +kernel
theorem s_0_129 : terms 128 entries 0 129 = (96661634886526969695466633317512966933555118937939986782367642937/29388021141588973688608293972376536040317656635637760000000000000 : Rat) := by
  rw [terms_split 128 entries 0 64 65, s_0_64, s_64_65]
  decide +kernel
theorem cesaro : cesLo 128 = (96661634886526969695466633317512966933555118937939986782367642937/29388021141588973688608293972376536040317656635637760000000000000 : Rat) := by
  rw [ces_terms_cap 128 700 (by decide), primes_eq, entries_eq]
  exact s_0_129
end FM06.Chunk0NextSum_128
namespace FM06.Lower.C0.Chunk0Next.N128
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨128, (11863283/1048576 : Rat), (2965821/262144 : Rat), (48520302621/10000000000 : Rat), (776433146743/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (96661634886526969695466633317512966933555118937939986782367642937/29388021141588973688608293972376536040317656635637760000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (642569097451/80000000000 : Rat)
theorem core_eq : coreData 128 = base := by
  unfold coreData; simp only [show 128<NP by decide,ite_true,FM06.Chunk0NextSum_128.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((409494440754+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,239019294925), (3,152543287641), (5,96505154507), (7,81746661919), (11,65211046224), (13,59946965636), (17,52339692219), (19,49468759935), (23,44892762064), (29,39894090261), (31,38559123869), (37,35226705811), (41,33422594797), (43,32617159212), (47,31162528814), (53,29294310661), (59,27719232786), (61,27244197752), (67,25954250504), (71,25184234521), (73,24823429391), (79,23822541092), (83,23216149055), (89,22383822118), (97,21394974343), (101,20943538546), (103,20730556087), (107,20315468759), (109,20118274821), (113,19738225738), (127,18546622790)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2982 3078 409494440754 weights = [2982, 2988, 2990, 3000, 3010, 3024, 3030, 3036, 3042, 3048, 3060, 3066] := by decide +kernel
theorem family (q : Nat) (lo : 2982≤q) (hi : q<3078) :
    sumDiv q (wList anchor) 0 ≤ 409494440754 ∨ Ankeny.Checker.checkGen q 128=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=409494440754) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2982.fallback
    · exact Q2988.fallback
    · exact Q2990.fallback
    · exact Q3000.fallback
    · exact Q3010.fallback
    · exact Q3024.fallback
    · exact Q3030.fallback
    · exact Q3036.fallback
    · exact Q3042.fallback
    · exact Q3048.fallback
    · exact Q3060.fallback
    · exact Q3066.fallback
def rowData : List FM06.LowerRows.Row := [⟨2982,2984,11819,11820⟩, ⟨2984,2986,11820,11821⟩, ⟨2986,2988,11821,11822⟩, ⟨2988,2990,11822,11823⟩, ⟨2990,2992,11823,11824⟩, ⟨2992,2994,11824,11825⟩, ⟨2994,2996,11825,11825⟩, ⟨2996,2998,11825,11826⟩, ⟨2998,3000,11826,11827⟩, ⟨3000,3002,11827,11828⟩, ⟨3002,3004,11828,11829⟩, ⟨3004,3006,11829,11830⟩, ⟨3006,3008,11830,11831⟩, ⟨3008,3010,11831,11832⟩, ⟨3010,3012,11832,11833⟩, ⟨3012,3014,11833,11834⟩, ⟨3014,3016,11834,11835⟩, ⟨3016,3018,11835,11836⟩, ⟨3018,3020,11836,11837⟩, ⟨3020,3022,11837,11838⟩, ⟨3022,3024,11838,11839⟩, ⟨3024,3026,11839,11840⟩, ⟨3026,3028,11840,11841⟩, ⟨3028,3030,11841,11842⟩, ⟨3030,3032,11842,11843⟩, ⟨3032,3034,11843,11844⟩, ⟨3034,3036,11844,11845⟩, ⟨3036,3038,11845,11846⟩, ⟨3038,3040,11846,11847⟩, ⟨3040,3042,11847,11848⟩, ⟨3042,3044,11848,11849⟩, ⟨3044,3046,11849,11850⟩, ⟨3046,3048,11850,11851⟩, ⟨3048,3050,11851,11852⟩, ⟨3050,3052,11852,11853⟩, ⟨3052,3054,11853,11854⟩, ⟨3054,3056,11854,11855⟩, ⟨3056,3058,11855,11856⟩, ⟨3058,3060,11856,11857⟩, ⟨3060,3062,11857,11858⟩, ⟨3062,3064,11858,11859⟩, ⟨3064,3066,11859,11860⟩, ⟨3066,3068,11860,11861⟩, ⟨3068,3070,11861,11862⟩, ⟨3070,3072,11862,11863⟩, ⟨3072,3075,11863,11864⟩, ⟨3075,3078,11864,11865⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2982 3078) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N128
namespace FM06.Chunk0NextSum_129
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 129 entries 0 32 = (13525316395146793932947671/5017658807616000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 129 entries 32 16 = (17236169774326561/66796544000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 129 entries 48 17 = (302962486770658965821/2057748116480000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 129 entries 32 33 = (79068267064827465078867/195100243293760000000000 : Rat) := by
  rw [terms_split 129 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 129 entries 0 65 = (31515055086783493395221492678021303/10163480628436039265088000000000000 : Rat) := by
  rw [terms_split 129 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_32 : terms 129 entries 65 32 = (57729977400168338751242543/401543063321656320000000000 : Rat) := by
  decide +kernel
theorem s_97_16 : terms 129 entries 97 16 = (116091328760672867764613/2591069277793280000000000 : Rat) := by
  decide +kernel
theorem s_113_17 : terms 129 entries 113 17 = (16181552339844201797/2172167360000000000000 : Rat) := by
  decide +kernel
theorem s_97_33 : terms 129 entries 97 33 = (2671668952105170158783021627927/51128598407715621760000000000000 : Rat) := by
  rw [terms_split 129 entries 97 16 17, s_97_16, s_113_17]
  decide +kernel
theorem s_65_65 : terms 129 entries 65 65 = (9139814148322527437606333319619562426255777/46625940288828330316686767309760000000000000 : Rat) := by
  rw [terms_split 129 entries 65 32 33, s_65_32, s_97_33]
  decide +kernel
theorem s_0_130 : terms 129 entries 0 130 = (94616727272255592341476616831524930661589866682365469921261763/28699239396082982117781537082398960976872711558240000000000000 : Rat) := by
  rw [terms_split 129 entries 0 65 65, s_0_65, s_65_65]
  decide +kernel
theorem cesaro : cesLo 129 = (94616727272255592341476616831524930661589866682365469921261763/28699239396082982117781537082398960976872711558240000000000000 : Rat) := by
  rw [ces_terms_cap 129 700 (by decide), primes_eq, entries_eq]
  exact s_0_130
end FM06.Chunk0NextSum_129
namespace FM06.Lower.C0.Chunk0Next.N129
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨129, (11909533/1048576 : Rat), (5954767/524288 : Rat), (49761036073737/10240000000000 : Rat), (38881224673/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (94616727272255592341476616831524930661589866682365469921261763/28699239396082982117781537082398960976872711558240000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (161265023783/20000000000 : Rat)
theorem core_eq : coreData 129 = base := by
  unfold coreData; simp only [show 129<NP by decide,ite_true,FM06.Chunk0NextSum_129.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((412117153113+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,239689415174), (3,153006386380), (5,96787393004), (7,81993905363), (11,65418995769), (13,60142364133), (17,52516884745), (19,49639052411), (23,45052011706), (29,40041186870), (31,38702954660), (37,35362334869), (41,33553749049), (43,32746306435), (47,31288035074), (53,29415105628), (59,27836020528), (61,27359769295), (67,26066502109), (71,25294489696), (73,24932745266), (79,23929236725), (83,23321246393), (89,22486711155), (97,21495215802), (101,21042561490), (103,20829003123), (107,20412786468), (109,20215054769), (113,19833964999), (127,18639062984)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3078 3174 412117153113 weights = [3078, 3080, 3090, 3094, 3096, 3102, 3108, 3120, 3132, 3150, 3162, 3168] := by decide +kernel
theorem family (q : Nat) (lo : 3078≤q) (hi : q<3174) :
    sumDiv q (wList anchor) 0 ≤ 412117153113 ∨ Ankeny.Checker.checkGen q 129=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=412117153113) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3078.fallback
    · exact Q3080.fallback
    · exact Q3090.fallback
    · exact Q3094.fallback
    · exact Q3096.fallback
    · exact Q3102.fallback
    · exact Q3108.fallback
    · exact Q3120.fallback
    · exact Q3132.fallback
    · exact Q3150.fallback
    · exact Q3162.fallback
    · exact Q3168.fallback
def rowData : List FM06.LowerRows.Row := [⟨3078,3081,11865,11867⟩, ⟨3081,3084,11867,11868⟩, ⟨3084,3087,11868,11870⟩, ⟨3087,3090,11870,11871⟩, ⟨3090,3093,11871,11873⟩, ⟨3093,3096,11873,11874⟩, ⟨3096,3099,11874,11875⟩, ⟨3099,3102,11875,11877⟩, ⟨3102,3105,11877,11878⟩, ⟨3105,3108,11878,11880⟩, ⟨3108,3111,11880,11881⟩, ⟨3111,3114,11881,11883⟩, ⟨3114,3117,11883,11884⟩, ⟨3117,3120,11884,11885⟩, ⟨3120,3123,11885,11887⟩, ⟨3123,3126,11887,11888⟩, ⟨3126,3129,11888,11890⟩, ⟨3129,3132,11890,11891⟩, ⟨3132,3135,11891,11892⟩, ⟨3135,3138,11892,11894⟩, ⟨3138,3141,11894,11895⟩, ⟨3141,3144,11895,11897⟩, ⟨3144,3147,11897,11898⟩, ⟨3147,3150,11898,11900⟩, ⟨3150,3153,11900,11901⟩, ⟨3153,3156,11901,11902⟩, ⟨3156,3159,11902,11904⟩, ⟨3159,3162,11904,11905⟩, ⟨3162,3165,11905,11907⟩, ⟨3165,3168,11907,11908⟩, ⟨3168,3171,11908,11909⟩, ⟨3171,3174,11909,11911⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3078 3174) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N129
namespace FM06.Chunk0NextSum_130
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_32 : terms 130 entries 0 32 = (2518114073340465861911621/933517917696000000000000 : Rat) := by
  decide +kernel
theorem s_32_16 : terms 130 entries 32 16 = (22487940970423049679/86835507200000000000 : Rat) := by
  decide +kernel
theorem s_48_17 : terms 130 entries 48 17 = (1842844113399546144759/12442197913600000000000 : Rat) := by
  decide +kernel
theorem s_32_33 : terms 130 entries 32 33 = (165198210449572390983832383/405808506051020800000000000 : Rat) := by
  rw [terms_split 130 entries 32 16 17, s_32_16, s_48_17]
  decide +kernel
theorem s_0_65 : terms 130 entries 0 65 = (252422647577767745905796195414599069/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 130 entries 0 32 33, s_0_32, s_32_33]
  decide +kernel
theorem s_65_16 : terms 130 entries 65 16 = (3839030055180730269153/36519633612800000000000 : Rat) := by
  decide +kernel
theorem s_81_17 : terms 130 entries 81 17 = (22422063878865897913/429235522560000000000 : Rat) := by
  decide +kernel
theorem s_65_33 : terms 130 entries 65 33 = (37059699963311691485720336143/235509675743538892800000000000 : Rat) := by
  rw [terms_split 130 entries 65 16 17, s_65_16, s_81_17]
  decide +kernel
theorem s_98_16 : terms 130 entries 98 16 = (36215635646034688959231/912558323921920000000000 : Rat) := by
  decide +kernel
theorem s_114_17 : terms 130 entries 114 17 = (131589271847657157/46492160000000000000 : Rat) := by
  decide +kernel
theorem s_98_33 : terms 130 entries 98 33 = (27100751387027524531482285549/637421989259461120000000000000 : Rat) := by
  rw [terms_split 130 entries 98 16 17, s_98_16, s_114_17]
  decide +kernel
theorem s_65_66 : terms 130 entries 65 66 = (433460221597893613511658976793125848921103/2168648385526899084497058944640000000000000 : Rat) := by
  rw [terms_split 130 entries 65 33 33, s_65_33, s_98_33]
  decide +kernel
theorem s_0_131 : terms 130 entries 0 131 = (1517342926206285736882170828042376768491790244530189894386409783/459187830337327713884504593318383375629963384931840000000000000 : Rat) := by
  rw [terms_split 130 entries 0 65 66, s_0_65, s_65_66]
  decide +kernel
theorem cesaro : cesLo 130 = (1517342926206285736882170828042376768491790244530189894386409783/459187830337327713884504593318383375629963384931840000000000000 : Rat) := by
  rw [ces_terms_cap 130 700 (by decide), primes_eq, entries_eq]
  exact s_0_131
end FM06.Chunk0NextSum_130
namespace FM06.Lower.C0.Chunk0Next.N130
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨130, (11955605/1048576 : Rat), (5977803/524288 : Rat), (4983728226357/1024000000000 : Rat), (778815840177/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1517342926206285736882170828042376768491790244530189894386409783/459187830337327713884504593318383375629963384931840000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (647551092813/80000000000 : Rat)
theorem core_eq : coreData 130 = base := by
  unfold coreData; simp only [show 130<NP by decide,ite_true,FM06.Chunk0NextSum_130.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((414714345723+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,240358963431), (3,153469440104), (5,97069452543), (7,82241050763), (11,65626934870), (13,60337779174), (17,52694131845), (19,49809413464), (23,45211351726), (29,40188396946), (31,38846904914), (37,35498098080), (41,33685045184), (43,32875598954), (47,31413692704), (53,29536059573), (59,27952973525), (61,27475507938), (67,26178925803), (71,25404919872), (73,25042237495), (79,24036112411), (83,23426525991), (89,22589785441), (97,21595645987), (101,21141774714), (103,20927641186), (107,20510296604), (109,20312027813), (113,19929898632), (127,18731701449)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3174 3276 414714345723 weights = [3174, 3180, 3186, 3190, 3192, 3198, 3204, 3210, 3216, 3220, 3230, 3234, 3240, 3264, 3270] := by decide +kernel
theorem family (q : Nat) (lo : 3174≤q) (hi : q<3276) :
    sumDiv q (wList anchor) 0 ≤ 414714345723 ∨ Ankeny.Checker.checkGen q 130=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=414714345723) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3174.fallback
    · exact Q3180.fallback
    · exact Q3186.fallback
    · exact Q3190.fallback
    · exact Q3192.fallback
    · exact Q3198.fallback
    · exact Q3204.fallback
    · exact Q3210.fallback
    · exact Q3216.fallback
    · exact Q3220.fallback
    · exact Q3230.fallback
    · exact Q3234.fallback
    · exact Q3240.fallback
    · exact Q3264.fallback
    · exact Q3270.fallback
def rowData : List FM06.LowerRows.Row := [⟨3174,3177,11911,11912⟩, ⟨3177,3180,11912,11914⟩, ⟨3180,3183,11914,11915⟩, ⟨3183,3186,11915,11916⟩, ⟨3186,3189,11916,11918⟩, ⟨3189,3192,11918,11919⟩, ⟨3192,3195,11919,11920⟩, ⟨3195,3198,11920,11922⟩, ⟨3198,3201,11922,11923⟩, ⟨3201,3204,11923,11925⟩, ⟨3204,3207,11925,11926⟩, ⟨3207,3210,11926,11927⟩, ⟨3210,3213,11927,11929⟩, ⟨3213,3216,11929,11930⟩, ⟨3216,3219,11930,11932⟩, ⟨3219,3222,11932,11933⟩, ⟨3222,3225,11933,11934⟩, ⟨3225,3228,11934,11936⟩, ⟨3228,3231,11936,11937⟩, ⟨3231,3234,11937,11938⟩, ⟨3234,3237,11938,11940⟩, ⟨3237,3240,11940,11941⟩, ⟨3240,3243,11941,11943⟩, ⟨3243,3246,11943,11944⟩, ⟨3246,3249,11944,11945⟩, ⟨3249,3252,11945,11947⟩, ⟨3252,3255,11947,11948⟩, ⟨3255,3258,11948,11949⟩, ⟨3258,3261,11949,11951⟩, ⟨3261,3264,11951,11952⟩, ⟨3264,3267,11952,11953⟩, ⟨3267,3270,11953,11955⟩, ⟨3270,3273,11955,11956⟩, ⟨3273,3276,11956,11957⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3174 3276) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N130
