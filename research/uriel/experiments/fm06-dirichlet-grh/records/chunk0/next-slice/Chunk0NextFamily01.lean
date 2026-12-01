import FamilyRows
import Chunk0NextLift01
namespace FM06.Chunk0NextSum_119
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 119 entries 0 30 = (19519882610984642755049/7528370304000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 119 entries 30 30 = (11583416097520083759615219/26968610679557120000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 119 entries 0 60 = (503568441778613710386461147523323/166614436531738348608000000000000 : Rat) := by
  rw [terms_split 119 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 119 entries 60 30 = (1587619701098281279307211163/9683724573594362880000000000 : Rat) := by
  decide +kernel
theorem s_90_30 : terms 119 entries 90 30 = (25774058215849944768432303/810281594848517120000000000 : Rat) := by
  decide +kernel
theorem s_60_60 : terms 119 entries 60 60 = (882357481804296411876034964950822730329/4507435542029995835179427596032000000000 : Rat) := by
  rw [terms_split 119 entries 60 30 30, s_60_30, s_90_30]
  decide +kernel
theorem s_0_120 : terms 119 entries 0 120 = (1555558851185309377679898137674556390435029013184108747499/483375963553547216603335501829954288212096704000000000000 : Rat) := by
  rw [terms_split 119 entries 0 60 60, s_0_60, s_60_60]
  decide +kernel
theorem cesaro : cesLo 119 = (1555558851185309377679898137674556390435029013184108747499/483375963553547216603335501829954288212096704000000000000 : Rat) := by
  rw [ces_terms_cap 119 700 (by decide), primes_eq, entries_eq]
  exact s_0_120
end FM06.Chunk0NextSum_119
namespace FM06.Lower.C0.Chunk0Next.N119
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨119, (11438613/1048576 : Rat), (5719307/524288 : Rat), (2446809546459/512000000000 : Rat), (764736288067/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1555558851185309377679898137674556390435029013184108747499/483375963553547216603335501829954288212096704000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (247908421383/32000000000 : Rat)
theorem core_eq : coreData 119 = base := by
  unfold coreData; simp only [show 119<NP by decide,ite_true,FM06.Chunk0NextSum_119.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((385832175113+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,232704619584), (3,148147871386), (5,93839409961), (7,79406525510), (11,63237238628), (13,58090389819), (17,50653415239), (19,47847117529), (23,43374695723), (29,38490213808), (31,37185979662), (37,33930823488), (41,32168929080), (43,31382440381), (47,29962207994), (53,28138555596), (59,26601426823), (61,26137922843), (67,24879462628), (71,24128401032), (73,23776517289), (79,22800533059), (83,22209342741), (89,21398033460), (97,20434407267), (101,19994589576), (103,19787095835), (107,19382785383), (109,19190722233), (113,18820607266)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2240 2314 385832175113 weights = [2240, 2244, 2250, 2256, 2262, 2268, 2280, 2310] := by decide +kernel
theorem family (q : Nat) (lo : 2240≤q) (hi : q<2314) :
    sumDiv q (wList anchor) 0 ≤ 385832175113 ∨ Ankeny.Checker.checkGen q 119=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=385832175113) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2240.fallback
    · exact Q2244.fallback
    · exact Q2250.fallback
    · exact Q2256.fallback
    · exact Q2262.fallback
    · exact Q2268.fallback
    · exact Q2280.fallback
    · exact Q2310.fallback
def rowData : List FM06.LowerRows.Row := [⟨2240,2242,11396,11397⟩, ⟨2242,2244,11397,11399⟩, ⟨2244,2246,11399,11400⟩, ⟨2246,2248,11400,11401⟩, ⟨2248,2250,11401,11402⟩, ⟨2250,2252,11402,11404⟩, ⟨2252,2254,11404,11405⟩, ⟨2254,2256,11405,11406⟩, ⟨2256,2258,11406,11408⟩, ⟨2258,2260,11408,11409⟩, ⟨2260,2262,11409,11410⟩, ⟨2262,2264,11410,11412⟩, ⟨2264,2266,11412,11413⟩, ⟨2266,2268,11413,11414⟩, ⟨2268,2270,11414,11416⟩, ⟨2270,2272,11416,11417⟩, ⟨2272,2274,11417,11418⟩, ⟨2274,2276,11418,11419⟩, ⟨2276,2278,11419,11421⟩, ⟨2278,2280,11421,11422⟩, ⟨2280,2282,11422,11423⟩, ⟨2282,2284,11423,11425⟩, ⟨2284,2286,11425,11426⟩, ⟨2286,2288,11426,11427⟩, ⟨2288,2290,11427,11428⟩, ⟨2290,2292,11428,11430⟩, ⟨2292,2294,11430,11431⟩, ⟨2294,2296,11431,11432⟩, ⟨2296,2298,11432,11434⟩, ⟨2298,2300,11434,11435⟩, ⟨2300,2302,11435,11436⟩, ⟨2302,2304,11436,11438⟩, ⟨2304,2306,11438,11439⟩, ⟨2306,2308,11439,11440⟩, ⟨2308,2310,11440,11441⟩, ⟨2310,2312,11441,11443⟩, ⟨2312,2314,11443,11444⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2240 2314) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N119
namespace FM06.Chunk0NextSum_120
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 120 entries 0 30 = (1220930848987597191929/470523144000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 120 entries 30 30 = (27384202838251870391310037/63455554540134400000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 120 entries 0 60 = (8067834401165452144866531183772463/2665830984507813577728000000000000 : Rat) := by
  rw [terms_split 120 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 120 entries 60 30 = (378653333989737629402314073/2278523429081026560000000000 : Rat) := by
  decide +kernel
theorem s_90_31 : terms 120 entries 90 31 = (9195956149770752676720009/272363561293619200000000000 : Rat) := by
  decide +kernel
theorem s_60_61 : terms 120 entries 60 61 = (6058816996152420744565913367934285384543/30302087677512577043223042662400000000000 : Rat) := by
  rw [terms_split 120 entries 60 30 31, s_60_30, s_90_31]
  decide +kernel
theorem s_0_121 : terms 120 entries 0 121 = (212096360245421053159781416135697193907124468466373619729479/65739131043282421458053628248873783196845151744000000000000 : Rat) := by
  rw [terms_split 120 entries 0 60 61, s_0_60, s_60_61]
  decide +kernel
theorem cesaro : cesLo 120 = (212096360245421053159781416135697193907124468466373619729479/65739131043282421458053628248873783196845151744000000000000 : Rat) := by
  rw [ces_terms_cap 120 700 (by decide), primes_eq, entries_eq]
  exact s_0_121
end FM06.Chunk0NextSum_120
namespace FM06.Lower.C0.Chunk0Next.N120
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨120, (5743287/524288 : Rat), (11486575/1048576 : Rat), (1531855268463/320000000000 : Rat), (766035939031/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (212096360245421053159781416135697193907124468466373619729479/65739131043282421458053628248873783196845151744000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1244740710771/160000000000 : Rat)
theorem core_eq : coreData 120 = base := by
  unfold coreData; simp only [show 120<NP by decide,ite_true,FM06.Chunk0NextSum_120.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((388471762886+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,233408441805), (3,148636188246), (5,94136249014), (7,79666840803), (11,63456477119), (13,58296487464), (17,50840428599), (19,48026889555), (23,43542866319), (29,38645598164), (31,37337923757), (37,34074120280), (41,32307502167), (43,31518893701), (47,30094813410), (53,28266176815), (59,26724804710), (61,26260011637), (67,24998031583), (71,24244851528), (73,23891970746), (79,22913203622), (83,22320314807), (89,21506657490), (97,20540214067), (101,20099098844), (103,19890992066), (107,19485478214), (109,19292842115), (113,18921617916)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2314 2390 388471762886 weights = [2322, 2328, 2340, 2346, 2352, 2370, 2376, 2380] := by decide +kernel
theorem family (q : Nat) (lo : 2314≤q) (hi : q<2390) :
    sumDiv q (wList anchor) 0 ≤ 388471762886 ∨ Ankeny.Checker.checkGen q 120=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=388471762886) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2322.fallback
    · exact Q2328.fallback
    · exact Q2340.fallback
    · exact Q2346.fallback
    · exact Q2352.fallback
    · exact Q2370.fallback
    · exact Q2376.fallback
    · exact Q2380.fallback
def rowData : List FM06.LowerRows.Row := [⟨2314,2316,11444,11445⟩, ⟨2316,2318,11445,11446⟩, ⟨2318,2320,11446,11448⟩, ⟨2320,2322,11448,11449⟩, ⟨2322,2324,11449,11450⟩, ⟨2324,2326,11450,11452⟩, ⟨2326,2328,11452,11453⟩, ⟨2328,2330,11453,11454⟩, ⟨2330,2332,11454,11455⟩, ⟨2332,2334,11455,11457⟩, ⟨2334,2336,11457,11458⟩, ⟨2336,2338,11458,11459⟩, ⟨2338,2340,11459,11460⟩, ⟨2340,2342,11460,11462⟩, ⟨2342,2344,11462,11463⟩, ⟨2344,2346,11463,11464⟩, ⟨2346,2348,11464,11465⟩, ⟨2348,2350,11465,11467⟩, ⟨2350,2352,11467,11468⟩, ⟨2352,2354,11468,11469⟩, ⟨2354,2356,11469,11470⟩, ⟨2356,2358,11470,11472⟩, ⟨2358,2360,11472,11473⟩, ⟨2360,2362,11473,11474⟩, ⟨2362,2364,11474,11475⟩, ⟨2364,2366,11475,11477⟩, ⟨2366,2368,11477,11478⟩, ⟨2368,2370,11478,11479⟩, ⟨2370,2372,11479,11480⟩, ⟨2372,2374,11480,11482⟩, ⟨2374,2376,11482,11483⟩, ⟨2376,2378,11483,11484⟩, ⟨2378,2380,11484,11485⟩, ⟨2380,2382,11485,11487⟩, ⟨2382,2384,11487,11488⟩, ⟨2384,2386,11488,11489⟩, ⟨2386,2388,11489,11490⟩, ⟨2388,2390,11490,11492⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2314 2390) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N120
namespace FM06.Chunk0NextSum_121
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 121 entries 0 30 = (215046220855018248105139/82812073344000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 121 entries 30 31 = (7565573122442785093686699/17450277498536960000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 121 entries 0 61 = (1388474351041517059932024800029807/458189700462280458672000000000000 : Rat) := by
  rw [terms_split 121 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_30 : terms 121 entries 61 30 = (11605862131696288808988366239/68925333729701053440000000000 : Rat) := by
  decide +kernel
theorem s_91_31 : terms 121 entries 91 31 = (29401678682774571291887751/823899772913198080000000000 : Rat) := by
  decide +kernel
theorem s_61_61 : terms 121 entries 61 61 = (850261470037663464994308223117693531849/4166537055657979343443168366080000000000 : Rat) := by
  rw [terms_split 121 entries 61 30 31, s_61_30, s_91_31]
  decide +kernel
theorem s_0_122 : terms 121 entries 0 122 = (292363204674068247613364413777753476305788214574523326881263/90391305184513329504823738842201451895662083648000000000000 : Rat) := by
  rw [terms_split 121 entries 0 61 61, s_0_61, s_61_61]
  decide +kernel
theorem cesaro : cesLo 121 = (292363204674068247613364413777753476305788214574523326881263/90391305184513329504823738842201451895662083648000000000000 : Rat) := by
  rw [ces_terms_cap 121 700 (by decide), primes_eq, entries_eq]
  exact s_0_122
end FM06.Chunk0NextSum_121
namespace FM06.Lower.C0.Chunk0Next.N121
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨121, (11/1 : Rat), (11534337/1048576 : Rat), (12275636563113/2560000000000 : Rat), (153467117999/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (292363204674068247613364413777753476305788214574523326881263/90391305184513329504823738842201451895662083648000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (62491550519/8000000000 : Rat)
theorem core_eq : coreData 121 = base := by
  unfold coreData; simp only [show 121<NP by decide,ite_true,FM06.Chunk0NextSum_121.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((391140174574+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,234111700187), (3,149124514503), (5,94432919823), (7,79927075469), (11,63675729840), (13,58502628561), (17,51027526593), (19,48206761375), (23,43711160317), (29,38801130926), (31,37490022748), (37,34217587876), (41,32446254430), (43,31655529893), (47,30227608274), (53,28393995721), (59,26848387079), (61,26382306909), (67,25116812420), (71,24361517057), (73,24007640703), (79,23026094690), (83,22431509770), (89,21615507652), (97,20646250764), (101,20203839693), (103,19995120685), (107,19588404948), (109,19395196627), (113,19022864577)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2390 2468 391140174574 weights = [2394, 2400, 2412, 2418, 2420, 2424, 2430, 2436, 2442, 2448, 2450, 2460] := by decide +kernel
theorem family (q : Nat) (lo : 2390≤q) (hi : q<2468) :
    sumDiv q (wList anchor) 0 ≤ 391140174574 ∨ Ankeny.Checker.checkGen q 121=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=391140174574) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2394.fallback
    · exact Q2400.fallback
    · exact Q2412.fallback
    · exact Q2418.fallback
    · exact Q2420.fallback
    · exact Q2424.fallback
    · exact Q2430.fallback
    · exact Q2436.fallback
    · exact Q2442.fallback
    · exact Q2448.fallback
    · exact Q2450.fallback
    · exact Q2460.fallback
def rowData : List FM06.LowerRows.Row := [⟨2390,2392,11492,11493⟩, ⟨2392,2394,11493,11494⟩, ⟨2394,2396,11494,11495⟩, ⟨2396,2398,11495,11497⟩, ⟨2398,2400,11497,11498⟩, ⟨2400,2402,11498,11499⟩, ⟨2402,2404,11499,11500⟩, ⟨2404,2406,11500,11501⟩, ⟨2406,2408,11501,11503⟩, ⟨2408,2410,11503,11504⟩, ⟨2410,2412,11504,11505⟩, ⟨2412,2414,11505,11506⟩, ⟨2414,2416,11506,11508⟩, ⟨2416,2418,11508,11509⟩, ⟨2418,2420,11509,11510⟩, ⟨2420,2422,11510,11511⟩, ⟨2422,2424,11511,11513⟩, ⟨2424,2426,11513,11514⟩, ⟨2426,2428,11514,11515⟩, ⟨2428,2430,11515,11516⟩, ⟨2430,2432,11516,11517⟩, ⟨2432,2434,11517,11519⟩, ⟨2434,2436,11519,11520⟩, ⟨2436,2438,11520,11521⟩, ⟨2438,2440,11521,11522⟩, ⟨2440,2442,11522,11523⟩, ⟨2442,2444,11523,11525⟩, ⟨2444,2446,11525,11526⟩, ⟨2446,2448,11526,11527⟩, ⟨2448,2450,11527,11528⟩, ⟨2450,2452,11528,11529⟩, ⟨2452,2454,11529,11531⟩, ⟨2454,2456,11531,11532⟩, ⟨2456,2458,11532,11533⟩, ⟨2458,2460,11533,11534⟩, ⟨2460,2462,11534,11535⟩, ⟨2462,2464,11535,11537⟩, ⟨2464,2466,11537,11538⟩, ⟨2466,2468,11538,11539⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2390 2468) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N121
