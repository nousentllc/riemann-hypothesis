import FamilyRows
import Chunk0After4098Lift04
namespace FM06.Chunk0After4098Sum_150
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_18 : terms 150 entries 0 18 = (1751179621552223647/792064000000000000 : Rat) := by
  decide +kernel
theorem s_18_19 : terms 150 entries 18 19 = (8090653742801380411/15085939200000000000 : Rat) := by
  decide +kernel
theorem s_0_37 : terms 150 entries 0 37 = (2564570692590163135726763/933517917696000000000000 : Rat) := by
  rw [terms_split 150 entries 0 18 19, s_0_18, s_18_19]
  decide +kernel
theorem s_37_19 : terms 150 entries 37 19 = (14447172850184469015893/43367656192000000000000 : Rat) := by
  decide +kernel
theorem s_56_19 : terms 150 entries 56 19 = (59069936828141447075663/319946838784000000000000 : Rat) := by
  decide +kernel
theorem s_37_38 : terms 150 entries 37 38 = (7015675775809130234386013280517/13550141117286878272000000000000 : Rat) := by
  rw [terms_split 150 entries 37 19 19, s_37_19, s_56_19]
  decide +kernel
theorem s_0_75 : terms 150 entries 0 75 = (92186504087764430646897052997510933035541/28235043572090619449869791744000000000000 : Rat) := by
  rw [terms_split 150 entries 0 37 38, s_0_37, s_37_38]
  decide +kernel
theorem s_75_19 : terms 150 entries 75 19 = (206275595043073988041/2689104384000000000000 : Rat) := by
  decide +kernel
theorem s_94_19 : terms 150 entries 94 19 = (84322891115672744189687/1205148501299200000000000 : Rat) := by
  decide +kernel
theorem s_75_38 : terms 150 entries 75 38 = (1160512159158866046548800422487/7912036421422627968000000000000 : Rat) := by
  rw [terms_split 150 entries 75 19 19, s_75_19, s_94_19]
  decide +kernel
theorem s_113_19 : terms 150 entries 113 19 = (365957223909689987493/13235066240000000000000 : Rat) := by
  decide +kernel
theorem s_132_19 : terms 150 entries 132 19 = (8628106425269492107/1452752384000000000000 : Rat) := by
  decide +kernel
theorem s_113_38 : terms 150 entries 113 38 = (5045615543289338030614750789/150213078379358720000000000000 : Rat) := by
  rw [terms_split 150 entries 113 19 19, s_113_19, s_132_19]
  decide +kernel
theorem s_75_76 : terms 150 entries 75 76 = (1673790608366647890377376554453408991264914089/9285088649308578869894017413880320000000000000 : Rat) := by
  rw [terms_split 150 entries 75 38 38, s_75_38, s_113_38]
  decide +kernel
theorem s_0_151 : terms 150 entries 0 151 = (294016736159677340806265831639839718916582096965735843710476410741458963/85340131049463464091877829362199591324593732438778975696640000000000000 : Rat) := by
  rw [terms_split 150 entries 0 75 76, s_0_75, s_75_76]
  decide +kernel
theorem cesaro : cesLo 150 = (294016736159677340806265831639839718916582096965735843710476410741458963/85340131049463464091877829362199591324593732438778975696640000000000000 : Rat) := by
  rw [ces_terms_cap 150 700 (by decide), primes_eq, entries_eq]
  exact s_0_151
end FM06.Chunk0After4098Sum_150
namespace FM06.Lower.C0.Chunk0After4098.N150
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨150, (3210595/262144 : Rat), (12842381/1048576 : Rat), (25653377142903/5120000000000 : Rat), (801776340541/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (294016736159677340806265831639839718916582096965735843710476410741458963/85340131049463464091877829362199591324593732438778975696640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (695204961493/80000000000 : Rat)
theorem core_eq : coreData 150 = base := by
  unfold coreData; simp only [show 150<NP by decide,ite_true,FM06.Chunk0After4098Sum_150.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((466048590632+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,253402049085), (3,162515233411), (5,102568307274), (7,87063856452), (11,69690708857), (13,64159126968), (17,56163849403), (19,53145871561), (23,48334553462), (29,43076920307), (31,41672368600), (37,38165201707), (41,36265754327), (43,35417559715), (47,33885362166), (53,31916779223), (59,30256339006), (61,29755397517), (67,28394732509), (71,27582192404), (73,27201380390), (79,26144683017), (83,25504249448), (89,24624889886), (97,23579655653), (101,23102269543), (103,22877021983), (107,22437884519), (109,22229238334), (113,21827027066), (127,20565170867), (131,20241174095), (137,19782555852), (139,19637182033), (149,18946800200)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5772 5942 466048590632 weights = [5772, 5790, 5796, 5808, 5810, 5814, 5820, 5838, 5850, 5874, 5880, 5910, 5916, 5922, 5928, 5934, 5940] := by decide +kernel
theorem family (q : Nat) (lo : 5772≤q) (hi : q<5942) :
    sumDiv q (wList anchor) 0 ≤ 466048590632 ∨ Ankeny.Checker.checkGen q 150=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=466048590632) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5772.fallback
    · exact Q5790.fallback
    · exact Q5796.fallback
    · exact Q5808.fallback
    · exact Q5810.fallback
    · exact Q5814.fallback
    · exact Q5820.fallback
    · exact Q5838.fallback
    · exact Q5850.fallback
    · exact Q5874.fallback
    · exact Q5880.fallback
    · exact Q5910.fallback
    · exact Q5916.fallback
    · exact Q5922.fallback
    · exact Q5928.fallback
    · exact Q5934.fallback
    · exact Q5940.fallback
def rowData : List FM06.LowerRows.Row := [⟨5772,5777,12794,12796⟩, ⟨5777,5782,12796,12797⟩, ⟨5782,5787,12797,12798⟩, ⟨5787,5792,12798,12799⟩, ⟨5792,5797,12799,12801⟩, ⟨5797,5802,12801,12802⟩, ⟨5802,5807,12802,12803⟩, ⟨5807,5812,12803,12804⟩, ⟨5812,5817,12804,12806⟩, ⟨5817,5822,12806,12807⟩, ⟨5822,5827,12807,12808⟩, ⟨5827,5832,12808,12810⟩, ⟨5832,5837,12810,12811⟩, ⟨5837,5842,12811,12812⟩, ⟨5842,5847,12812,12813⟩, ⟨5847,5852,12813,12815⟩, ⟨5852,5857,12815,12816⟩, ⟨5857,5862,12816,12817⟩, ⟨5862,5867,12817,12818⟩, ⟨5867,5872,12818,12820⟩, ⟨5872,5877,12820,12821⟩, ⟨5877,5882,12821,12822⟩, ⟨5882,5887,12822,12823⟩, ⟨5887,5892,12823,12825⟩, ⟨5892,5897,12825,12826⟩, ⟨5897,5902,12826,12827⟩, ⟨5902,5907,12827,12828⟩, ⟨5907,5912,12828,12830⟩, ⟨5912,5917,12830,12831⟩, ⟨5917,5922,12831,12832⟩, ⟨5922,5927,12832,12833⟩, ⟨5927,5932,12833,12835⟩, ⟨5932,5937,12835,12836⟩, ⟨5937,5942,12836,12837⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5772 5942) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N150
namespace FM06.Chunk0After4098Sum_151
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 151 entries 0 19 = (3306428704390953889/1495020800000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 151 entries 19 19 = (514725536492477518085929/842851423104000000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 151 entries 0 38 = (3680001575160640885760071703/1303891151541888000000000000 : Rat) := by
  rw [terms_split 151 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 151 entries 38 19 = (921679146683691198213/3539738424320000000000 : Rat) := by
  decide +kernel
theorem s_57_19 : terms 151 entries 57 19 = (179314270130400951161031/966239453127680000000000 : Rat) := by
  decide +kernel
theorem s_38_38 : terms 151 entries 38 38 = (246612486848793338133697636881/552992245597383410560000000000 : Rat) := by
  rw [terms_split 151 entries 38 19 19, s_38_19, s_57_19]
  decide +kernel
theorem s_0_76 : terms 151 entries 0 76 = (3483574051430748561353897443630283957978741/1065872894846420884232584638336000000000000 : Rat) := by
  rw [terms_split 151 entries 0 38 38, s_0_38, s_38_38]
  decide +kernel
theorem s_76_19 : terms 151 entries 76 19 = (157026635538155297939/2030273809920000000000 : Rat) := by
  decide +kernel
theorem s_95_19 : terms 151 entries 95 19 = (83815985686643969143719471/1028172443883412480000000000 : Rat) := by
  decide +kernel
theorem s_76_38 : terms 151 entries 76 38 = (857874224462639384349551561934209/5400123098349372040719360000000000 : Rat) := by
  rw [terms_split 151 entries 76 19 19, s_76_19, s_95_19]
  decide +kernel
theorem s_114_19 : terms 151 entries 114 19 = (317797273438708257771/17685796480000000000000 : Rat) := by
  decide +kernel
theorem s_133_19 : terms 151 entries 133 19 = (7233686864034541851/1096828049920000000000 : Rat) := by
  decide +kernel
theorem s_114_38 : terms 151 entries 114 38 = (1232674041217497231688729047/50181802732927360000000000000 : Rat) := by
  rw [terms_split 151 entries 114 19 19, s_114_19, s_133_19]
  decide +kernel
theorem s_76_76 : terms 151 entries 76 76 = (16073270211726992322730009130504723349441078379/87628024127849713084624789343495520000000000000 : Rat) := by
  rw [terms_split 151 entries 76 38 38, s_76_38, s_114_38]
  decide +kernel
theorem s_0_152 : terms 151 entries 0 152 = (22239981655639280207423648003114054925602901428251829023914173172098256959/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [terms_split 151 entries 0 76 76, s_0_76, s_76_76]
  decide +kernel
theorem cesaro : cesLo 151 = (22239981655639280207423648003114054925602901428251829023914173172098256959/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat) := by
  rw [ces_terms_cap 151 700 (by decide), primes_eq, entries_eq]
  exact s_0_152
end FM06.Chunk0After4098Sum_151
namespace FM06.Lower.C0.Chunk0After4098.N151
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨151, (12885117/1048576 : Rat), (6442559/524288 : Rat), (12844017250959/2560000000000 : Rat), (802859383011/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (22239981655639280207423648003114054925602901428251829023914173172098256959/6443179894234491538936776116846069145006826799127812665096320000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (17436983767/2000000000 : Rat)
theorem core_eq : coreData 151 = base := by
  unfold coreData; simp only [show 151<NP by decide,ite_true,FM06.Chunk0After4098Sum_151.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((468586948326+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,254031062791), (3,162951393768), (5,102833457777), (7,87296422133), (11,69886717933), (13,64343468807), (17,56331277913), (19,53306893855), (23,48485329038), (29,43216427613), (31,41808849847), (37,38294086832), (41,36390497768), (43,35540446053), (47,34004880654), (53,32031942208), (59,30367799248), (61,29865734548), (67,28502003861), (71,27687621074), (73,27305942248), (79,26246827585), (83,25604919976), (89,24723524397), (97,23675850129), (101,23197341460), (103,22971563243), (107,22531385776), (109,22322244324), (113,21919074817), (127,20654182322), (131,20329398215), (137,19869660107), (139,19723930191), (149,19031844898), (151,18900811434)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 5942 6112 468586948326 weights = [5950, 5964, 5970, 5980, 6000, 6006, 6018, 6020, 6030, 6042, 6048, 6060, 6072, 6084, 6090] := by decide +kernel
theorem family (q : Nat) (lo : 5942≤q) (hi : q<6112) :
    sumDiv q (wList anchor) 0 ≤ 468586948326 ∨ Ankeny.Checker.checkGen q 151=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=468586948326) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q5950.fallback
    · exact Q5964.fallback
    · exact Q5970.fallback
    · exact Q5980.fallback
    · exact Q6000.fallback
    · exact Q6006.fallback
    · exact Q6018.fallback
    · exact Q6020.fallback
    · exact Q6030.fallback
    · exact Q6042.fallback
    · exact Q6048.fallback
    · exact Q6060.fallback
    · exact Q6072.fallback
    · exact Q6084.fallback
    · exact Q6090.fallback
def rowData : List FM06.LowerRows.Row := [⟨5942,5947,12837,12838⟩, ⟨5947,5952,12838,12840⟩, ⟨5952,5957,12840,12841⟩, ⟨5957,5962,12841,12842⟩, ⟨5962,5967,12842,12843⟩, ⟨5967,5972,12843,12845⟩, ⟨5972,5977,12845,12846⟩, ⟨5977,5982,12846,12847⟩, ⟨5982,5987,12847,12848⟩, ⟨5987,5992,12848,12849⟩, ⟨5992,5997,12849,12851⟩, ⟨5997,6002,12851,12852⟩, ⟨6002,6007,12852,12853⟩, ⟨6007,6012,12853,12854⟩, ⟨6012,6017,12854,12856⟩, ⟨6017,6022,12856,12857⟩, ⟨6022,6027,12857,12858⟩, ⟨6027,6032,12858,12859⟩, ⟨6032,6037,12859,12861⟩, ⟨6037,6042,12861,12862⟩, ⟨6042,6047,12862,12863⟩, ⟨6047,6052,12863,12864⟩, ⟨6052,6057,12864,12865⟩, ⟨6057,6062,12865,12867⟩, ⟨6062,6067,12867,12868⟩, ⟨6067,6072,12868,12869⟩, ⟨6072,6077,12869,12870⟩, ⟨6077,6082,12870,12872⟩, ⟨6082,6087,12872,12873⟩, ⟨6087,6092,12873,12874⟩, ⟨6092,6097,12874,12875⟩, ⟨6097,6102,12875,12876⟩, ⟨6102,6107,12876,12878⟩, ⟨6107,6112,12878,12879⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 5942 6112) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N151
namespace FM06.Chunk0After4098Sum_152
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_19 : terms 152 entries 0 19 = (26635164946971907519/12039372800000000000 : Rat) := by
  decide +kernel
theorem s_19_19 : terms 152 entries 19 19 = (27308926969050518991707/44654380032000000000000 : Rat) := by
  decide +kernel
theorem s_0_38 : terms 152 entries 0 38 = (390151914654980968892892923/138160651819008000000000000 : Rat) := by
  rw [terms_split 152 entries 0 19 19, s_0_19, s_19_19]
  decide +kernel
theorem s_38_19 : terms 152 entries 38 19 = (465229649756554952049/1781590200320000000000 : Rat) := by
  decide +kernel
theorem s_57_19 : terms 152 entries 57 19 = (181418729776377561095073/972638389903360000000000 : Rat) := by
  decide +kernel
theorem s_38_38 : terms 152 entries 38 38 = (79740342166798535673346755261/178129422687792907878400000000 : Rat) := by
  rw [terms_split 152 entries 38 19 19, s_38_19, s_57_19]
  decide +kernel
theorem s_0_76 : terms 152 entries 0 76 = (369489915744245365626226884195148202855231/112940174288362477799479166976000000000000 : Rat) := by
  rw [terms_split 152 entries 0 38 38, s_0_38, s_38_38]
  decide +kernel
theorem s_76_19 : terms 152 entries 76 19 = (637386299176020419389/8174877327360000000000 : Rat) := by
  decide +kernel
theorem s_95_19 : terms 152 entries 95 19 = (17125959184021256481089439/206996306583150592000000000 : Rat) := by
  decide +kernel
theorem s_76_38 : terms 152 entries 76 38 = (1747142431890466976066744887683911/10871771005948404638269440000000000 : Rat) := by
  rw [terms_split 152 entries 76 19 19, s_76_19, s_95_19]
  decide +kernel
theorem s_114_19 : terms 152 entries 114 19 = (662171734217018428659/35605841920000000000000 : Rat) := by
  decide +kernel
theorem s_133_20 : terms 152 entries 133 20 = (4975536338930613924789/666871454351360000000000 : Rat) := by
  decide +kernel
theorem s_114_39 : terms 152 entries 114 39 = (198763102570815003358122847269/7627634015404958720000000000000 : Rat) := by
  rw [terms_split 152 entries 114 19 20, s_114_19, s_133_20]
  decide +kernel
theorem s_76_77 : terms 152 entries 76 77 = (19900634738418486051706090547394224235825944717239/106555677339465251110903743841690552320000000000000 : Rat) := by
  rw [terms_split 152 entries 76 38 39, s_76_38, s_114_39]
  decide +kernel
theorem s_0_153 : terms 152 entries 0 153 = (178260474052717394214000213573374740803787092676970053406157285044790146047/51545439153875932311494208934768553160054614393022501320770560000000000000 : Rat) := by
  rw [terms_split 152 entries 0 76 77, s_0_76, s_76_77]
  decide +kernel
theorem cesaro : cesLo 152 = (178260474052717394214000213573374740803787092676970053406157285044790146047/51545439153875932311494208934768553160054614393022501320770560000000000000 : Rat) := by
  rw [ces_terms_cap 152 700 (by decide), primes_eq, entries_eq]
  exact s_0_153
end FM06.Chunk0After4098Sum_152
namespace FM06.Lower.C0.Chunk0After4098.N152
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨152, (12927713/1048576 : Rat), (6463857/524288 : Rat), (51438452250063/10240000000000 : Rat), (401917060617/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (178260474052717394214000213573374740803787092676970053406157285044790146047/51545439153875932311494208934768553160054614393022501320770560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (349931022057/40000000000 : Rat)
theorem core_eq : coreData 152 = base := by
  unfold coreData; simp only [show 152<NP by decide,ite_true,FM06.Chunk0After4098Sum_152.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((471037326138+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,254629794321), (3,163361167972), (5,103084798974), (7,87516004712), (11,70070766238), (13,64516205370), (17,56487649274), (19,53457078717), (23,48625636493), (29,43345899534), (31,41935418102), (37,38413376994), (41,36505828025), (43,35654002308), (47,34115223268), (53,32138136170), (59,30470472085), (61,29967341058), (67,28600701271), (71,27784572555), (73,27402072901), (79,26340671486), (83,25697370868), (89,24814053069), (97,23764078222), (101,23284512511), (103,23058234295), (107,22617078745), (109,22407471388), (113,22003401109), (127,20735658785), (131,20410136680), (137,19949349378), (139,19803285847), (149,19109606843), (151,18978269907)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 6112 6297 471037326138 weights = [6120, 6132, 6138, 6150, 6156, 6160, 6162, 6174, 6180, 6204, 6210, 6216, 6222, 6240, 6258, 6270] := by decide +kernel
theorem family (q : Nat) (lo : 6112≤q) (hi : q<6297) :
    sumDiv q (wList anchor) 0 ≤ 471037326138 ∨ Ankeny.Checker.checkGen q 152=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=471037326138) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q6120.fallback
    · exact Q6132.fallback
    · exact Q6138.fallback
    · exact Q6150.fallback
    · exact Q6156.fallback
    · exact Q6160.fallback
    · exact Q6162.fallback
    · exact Q6174.fallback
    · exact Q6180.fallback
    · exact Q6204.fallback
    · exact Q6210.fallback
    · exact Q6216.fallback
    · exact Q6222.fallback
    · exact Q6240.fallback
    · exact Q6258.fallback
    · exact Q6270.fallback
def rowData : List FM06.LowerRows.Row := [⟨6112,6117,12879,12880⟩, ⟨6117,6122,12880,12881⟩, ⟨6122,6127,12881,12882⟩, ⟨6127,6132,12882,12884⟩, ⟨6132,6137,12884,12885⟩, ⟨6137,6142,12885,12886⟩, ⟨6142,6147,12886,12887⟩, ⟨6147,6153,12887,12889⟩, ⟨6153,6159,12889,12890⟩, ⟨6159,6165,12890,12892⟩, ⟨6165,6171,12892,12893⟩, ⟨6171,6177,12893,12894⟩, ⟨6177,6183,12894,12896⟩, ⟨6183,6189,12896,12897⟩, ⟨6189,6195,12897,12899⟩, ⟨6195,6201,12899,12900⟩, ⟨6201,6207,12900,12902⟩, ⟨6207,6213,12902,12903⟩, ⟨6213,6219,12903,12904⟩, ⟨6219,6225,12904,12906⟩, ⟨6225,6231,12906,12907⟩, ⟨6231,6237,12907,12909⟩, ⟨6237,6243,12909,12910⟩, ⟨6243,6249,12910,12912⟩, ⟨6249,6255,12912,12913⟩, ⟨6255,6261,12913,12914⟩, ⟨6261,6267,12914,12916⟩, ⟨6267,6273,12916,12917⟩, ⟨6273,6279,12917,12919⟩, ⟨6279,6285,12919,12920⟩, ⟨6285,6291,12920,12921⟩, ⟨6291,6297,12921,12923⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 6112 6297) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N152
