import FamilyRows
import Chunk0After16389Lift04
namespace FM06.Chunk0After16389Sum_200
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 200 entries 0 25 = (345989468974607287183/138452787200000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 200 entries 25 25 = (1358090440363395523085129/2206840919808000000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 200 entries 0 50 = (2655064522025087375194334213567/852520302049188864000000000000 : Rat) := by
  rw [terms_split 200 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 200 entries 50 25 = (37406638892645343968706069/135657459644416000000000000 : Rat) := by
  decide +kernel
theorem s_75_25 : terms 200 entries 75 25 = (26074743539380509941447/208674500198400000000000 : Rat) := by
  decide +kernel
theorem s_50_50 : terms 200 entries 50 50 = (13846490654854499916690625410806023/34555972399271394757632000000000000 : Rat) := by
  rw [terms_split 200 entries 50 25 25, s_50_25, s_75_25]
  decide +kernel
theorem s_0_100 : terms 200 entries 0 100 = (16854288856898021923171560320832754559702091290189/4794867843006230967687689417429601792000000000000 : Rat) := by
  rw [terms_split 200 entries 0 50 50, s_0_50, s_50_50]
  decide +kernel
theorem s_100_25 : terms 200 entries 100 25 = (17041668014705554693329009/154432947125248000000000000 : Rat) := by
  decide +kernel
theorem s_125_25 : terms 200 entries 125 25 = (7762997093553868024449513/120847207063040000000000000 : Rat) := by
  decide +kernel
theorem s_100_50 : terms 200 entries 100 50 = (6363868169833918683515296182082787757/36450762380078814392796160000000000000 : Rat) := by
  rw [terms_split 200 entries 100 25 25, s_100_25, s_125_25]
  decide +kernel
theorem s_150_25 : terms 200 entries 150 25 = (901098442743875611965291/27919481278208000000000000 : Rat) := by
  decide +kernel
theorem s_175_26 : terms 200 entries 175 26 = (407425433082692233579001583/47944803311012864000000000000 : Rat) := by
  decide +kernel
theorem s_150_51 : terms 200 entries 150 51 = (213195681064191856356325117128266085573/5228882962614017917007229952000000000000 : Rat) := by
  rw [terms_split 200 entries 150 25 26, s_150_25, s_175_26]
  decide +kernel
theorem s_100_101 : terms 200 entries 100 101 = (20042513164304762999317370821441526957961599171538076307526903/93064829288811573235153178581392389430212668643840000000000000 : Rat) := by
  rw [terms_split 200 entries 100 50 51, s_100_50, s_150_51]
  decide +kernel
theorem s_0_201 : terms 200 entries 0 201 = (125048281033359940583511987201823556261471331343474712274910630821957143732673227838431356831753/33521150636402272846727341479718240819946545299027141092772220735678916138204317440000000000000 : Rat) := by
  rw [terms_split 200 entries 0 100 101, s_0_100, s_100_101]
  decide +kernel
theorem cesaro : cesLo 200 = (125048281033359940583511987201823556261471331343474712274910630821957143732673227838431356831753/33521150636402272846727341479718240819946545299027141092772220735678916138204317440000000000000 : Rat) := by
  rw [ces_terms_cap 200 700 (by decide), primes_eq, entries_eq]
  exact s_0_201
end FM06.Chunk0After16389Sum_200
namespace FM06.Lower.C0.Chunk0After16389.N200
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨200, (926819/65536 : Rat), (14829105/1048576 : Rat), (54252629802081/10240000000000 : Rat), (211951411379/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (125048281033359940583511987201823556261471331343474712274910630821957143732673227838431356831753/33521150636402272846727341479718240819946545299027141092772220735678916138204317440000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (401050626641/40000000000 : Rat)
theorem core_eq : coreData 200 = base := by
  unfold coreData; simp only [show 200<NP by decide,ite_true,FM06.Chunk0After16389Sum_200.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((588865273723+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,281992620486), (3,182203072020), (5,114592380802), (7,97590238544), (11,78541271761), (13,72476198381), (17,63709069564), (19,60399301252), (23,55122094629), (29,49353360206), (31,47811840718), (37,43961353049), (41,41875103243), (43,40943221587), (47,39259420470), (53,37095118988), (59,35268560211), (61,34717310429), (67,33219395915), (71,32324481874), (73,31904942353), (79,30740351866), (83,30034192481), (89,29064136035), (97,27910350244), (101,27383087091), (103,27134247090), (107,26648957335), (109,26418326835), (113,25973610978), (127,24577276909), (131,24218454670), (137,23710325450), (139,23549208512), (149,22783618437), (151,22638588372), (157,22224274095), (163,21828443067), (167,21579890747), (173,21216054021), (179,20873718531), (181,20764202230), (191,20233244820), (193,20133416929), (197,19936640499), (199,19839640500)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 22051 22307 588865273723 weights = [22080, 22110, 22134, 22140, 22176, 22200, 22218, 22230, 22260, 22302] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 22051≤q) (hi : q<22307) : sumDiv q (wList anchor) 0 ≤ 588865273723 ∨ Ankeny.Checker.checkGen q 200=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=588865273723) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q22080.fallback
    · exact Q22110.fallback
    · exact Q22134.fallback
    · exact Q22140.fallback
    · exact Q22176.fallback
    · exact Q22200.fallback
    · exact Q22218.fallback
    · exact Q22230.fallback
    · exact Q22260.fallback
    · exact Q22302.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 22307 22563 588865273723 weights = [22308, 22320, 22330, 22344, 22350, 22386, 22410, 22428, 22440, 22470, 22506, 22512, 22542, 22560] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 22307≤q) (hi : q<22563) : sumDiv q (wList anchor) 0 ≤ 588865273723 ∨ Ankeny.Checker.checkGen q 200=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=588865273723) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q22308.fallback
    · exact Q22320.fallback
    · exact Q22330.fallback
    · exact Q22344.fallback
    · exact Q22350.fallback
    · exact Q22386.fallback
    · exact Q22410.fallback
    · exact Q22428.fallback
    · exact Q22440.fallback
    · exact Q22470.fallback
    · exact Q22506.fallback
    · exact Q22512.fallback
    · exact Q22542.fallback
    · exact Q22560.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 22563 22600 588865273723 weights = [22572] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 22563≤q) (hi : q<22600) : sumDiv q (wList anchor) 0 ≤ 588865273723 ∨ Ankeny.Checker.checkGen q 200=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=588865273723) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q22572.fallback
theorem family (q : Nat) (lo : 22051≤q) (hi : q<22600) : sumDiv q (wList anchor) 0 ≤ 588865273723 ∨ Ankeny.Checker.checkGen q 200=true := by
  by_cases bound0 : q < 22307
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 22563
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨22051,22072,14774,14776⟩, ⟨22072,22093,14776,14777⟩, ⟨22093,22114,14777,14779⟩, ⟨22114,22135,14779,14780⟩, ⟨22135,22156,14780,14781⟩, ⟨22156,22177,14781,14783⟩, ⟨22177,22198,14783,14784⟩, ⟨22198,22219,14784,14786⟩, ⟨22219,22240,14786,14787⟩, ⟨22240,22261,14787,14788⟩, ⟨22261,22282,14788,14790⟩, ⟨22282,22303,14790,14791⟩, ⟨22303,22324,14791,14793⟩, ⟨22324,22345,14793,14794⟩, ⟨22345,22366,14794,14795⟩, ⟨22366,22387,14795,14797⟩, ⟨22387,22408,14797,14798⟩, ⟨22408,22429,14798,14799⟩, ⟨22429,22450,14799,14801⟩, ⟨22450,22471,14801,14802⟩, ⟨22471,22492,14802,14804⟩, ⟨22492,22513,14804,14805⟩, ⟨22513,22534,14805,14806⟩, ⟨22534,22556,14806,14808⟩, ⟨22556,22578,14808,14809⟩, ⟨22578,22600,14809,14811⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 22051 22600) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N200
namespace FM06.Chunk0After16389Sum_201
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 201 entries 0 25 = (724576969341479314841/289885523200000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 201 entries 25 25 = (45545833511745617234683393/73929170813568000000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 201 entries 0 50 = (22244953461872374636512389309941/7139857529661956736000000000000 : Rat) := by
  rw [terms_split 201 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 201 entries 50 25 = (93732635636106769393513/339143649111040000000000 : Rat) := by
  decide +kernel
theorem s_75_26 : terms 201 entries 75 26 = (21919980053685479074909/174764893916160000000000 : Rat) := by
  decide +kernel
theorem s_50_51 : terms 201 entries 50 51 = (34711981324735281324258935380843/86389930998178486894080000000000 : Rat) := by
  rw [terms_split 201 entries 50 25 26, s_50_25, s_75_26]
  decide +kernel
theorem s_0_101 : terms 201 entries 0 101 = (4216376313471203598289475203517618293654722311813/1198716960751557741921922354357400448000000000000 : Rat) := by
  rw [terms_split 201 entries 0 50 51, s_0_50, s_50_51]
  decide +kernel
theorem s_101_25 : terms 201 entries 101 25 = (749234488864778247454644277/6466879660869760000000000000 : Rat) := by
  decide +kernel
theorem s_126_25 : terms 201 entries 126 25 = (194450966443407688548553/3238705149289472000000000 : Rat) := by
  decide +kernel
theorem s_101_50 : terms 201 entries 101 50 = (26848476832446393098992014357323071059/152637567466580035269833920000000000000 : Rat) := by
  rw [terms_split 201 entries 101 25 25, s_101_25, s_126_25]
  decide +kernel
theorem s_151_25 : terms 201 entries 151 25 = (1233532015771545625048027/37412104912798720000000000 : Rat) := by
  decide +kernel
theorem s_176_26 : terms 201 entries 176 26 = (2224818952736021954103727/239724016555064320000000000 : Rat) := by
  decide +kernel
theorem s_151_51 : terms 201 entries 151 51 = (18503047336023578880790950778421817721/437918948118924000549355508480000000000 : Rat) := by
  rw [terms_split 201 entries 151 25 26, s_151_25, s_176_26]
  decide +kernel
theorem s_101_101 : terms 201 entries 101 101 = (170029347821243563660378475220977078280303458144165145026061257/779417945293796925844407870619161261478031099892160000000000000 : Rat) := by
  rw [terms_split 201 entries 101 50 51, s_101_50, s_151_51]
  decide +kernel
theorem s_0_202 : terms 201 entries 0 202 = (62610082266970621145162378291883485618620881307338644627457314013246173609140254379587477990839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 201 entries 0 101 101, s_0_101, s_101_101]
  decide +kernel
theorem cesaro : cesLo 201 = (62610082266970621145162378291883485618620881307338644627457314013246173609140254379587477990839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 201 700 (by decide), primes_eq, entries_eq]
  exact s_0_202
end FM06.Chunk0After16389Sum_201
namespace FM06.Lower.C0.Chunk0After16389.N201
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨201, (7433065/524288 : Rat), (14866131/1048576 : Rat), (27150575052351/5120000000000 : Rat), (169712755049/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (62610082266970621145162378291883485618620881307338644627457314013246173609140254379587477990839/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1608209763703/160000000000 : Rat)
theorem core_eq : coreData 201 = base := by
  unfold coreData; simp only [show 201<NP by decide,ite_true,FM06.Chunk0After16389Sum_201.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((591280441228+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,282506464816), (3,182552897402), (5,114807674904), (7,97778095426), (11,78698528641), (13,72623744688), (17,63842601386), (19,60527547878), (23,55241921612), (29,49463978766), (31,47919998150), (37,44063353006), (41,41973761857), (43,41040384997), (47,39353879002), (53,37186093525), (59,35356583877), (61,34804442367), (67,33304096498), (71,32407726066), (73,31987502343), (79,30821008193), (83,30113690693), (89,29142038166), (97,27986345431), (101,27458207558), (103,27208953462), (107,26722855639), (109,26491840086), (113,26046380481), (127,24647698083), (131,24288268778), (137,23779277040), (139,23617885858), (149,22850988063), (151,22705709327), (157,22290682758), (163,21894168722), (167,21645186147), (173,21280717699), (179,20937785619), (181,20828078012), (191,20296189681), (193,20196186158), (197,19999062891), (199,19901891597)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 22600 22856 591280441228 weights = [22610, 22620, 22638, 22650, 22680, 22770, 22800, 22848] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 22600≤q) (hi : q<22856) : sumDiv q (wList anchor) 0 ≤ 591280441228 ∨ Ankeny.Checker.checkGen q 201=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=591280441228) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q22610.fallback
    · exact Q22620.fallback
    · exact Q22638.fallback
    · exact Q22650.fallback
    · exact Q22680.fallback
    · exact Q22770.fallback
    · exact Q22800.fallback
    · exact Q22848.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 22856 23112 591280441228 weights = [22860, 22890, 22920, 22932, 22950, 22968, 23010, 23058, 23100] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 22856≤q) (hi : q<23112) : sumDiv q (wList anchor) 0 ≤ 591280441228 ∨ Ankeny.Checker.checkGen q 201=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=591280441228) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q22860.fallback
    · exact Q22890.fallback
    · exact Q22920.fallback
    · exact Q22932.fallback
    · exact Q22950.fallback
    · exact Q22968.fallback
    · exact Q23010.fallback
    · exact Q23058.fallback
    · exact Q23100.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 23112 23172 591280441228 weights = [23142, 23160, 23166] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 23112≤q) (hi : q<23172) : sumDiv q (wList anchor) 0 ≤ 591280441228 ∨ Ankeny.Checker.checkGen q 201=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=591280441228) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q23142.fallback
    · exact Q23160.fallback
    · exact Q23166.fallback
theorem family (q : Nat) (lo : 22600≤q) (hi : q<23172) : sumDiv q (wList anchor) 0 ≤ 591280441228 ∨ Ankeny.Checker.checkGen q 201=true := by
  by_cases bound0 : q < 22856
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 23112
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨22600,22622,14811,14812⟩, ⟨22622,22644,14812,14814⟩, ⟨22644,22666,14814,14815⟩, ⟨22666,22688,14815,14816⟩, ⟨22688,22710,14816,14818⟩, ⟨22710,22732,14818,14819⟩, ⟨22732,22754,14819,14821⟩, ⟨22754,22776,14821,14822⟩, ⟨22776,22798,14822,14824⟩, ⟨22798,22820,14824,14825⟩, ⟨22820,22842,14825,14826⟩, ⟨22842,22864,14826,14828⟩, ⟨22864,22886,14828,14829⟩, ⟨22886,22908,14829,14831⟩, ⟨22908,22930,14831,14832⟩, ⟨22930,22952,14832,14834⟩, ⟨22952,22974,14834,14835⟩, ⟨22974,22996,14835,14836⟩, ⟨22996,23018,14836,14838⟩, ⟨23018,23040,14838,14839⟩, ⟨23040,23062,14839,14841⟩, ⟨23062,23084,14841,14842⟩, ⟨23084,23106,14842,14843⟩, ⟨23106,23128,14843,14845⟩, ⟨23128,23150,14845,14846⟩, ⟨23150,23172,14846,14848⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 22600 23172) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N201
namespace FM06.Chunk0After16389Sum_202
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 202 entries 0 25 = (8740110539830321376609/3495932876800000000000 : Rat) := by
  decide +kernel
theorem s_25_25 : terms 202 entries 25 25 = (68732978517067075549793729/111445466450304000000000000 : Rat) := by
  decide +kernel
theorem s_0_50 : terms 202 entries 0 50 = (67093107720607063439215980520471/21526137626742018816000000000000 : Rat) := by
  rw [terms_split 202 entries 0 25 25, s_0_25, s_25_25]
  decide +kernel
theorem s_50_25 : terms 202 entries 50 25 = (37954400158784498623678383/137014034240860160000000000 : Rat) := by
  decide +kernel
theorem s_75_26 : terms 202 entries 75 26 = (132666042947323199191673/1053806226001920000000000 : Rat) := by
  decide +kernel
theorem s_50_51 : terms 202 entries 50 51 = (14061942330232666268013558635391749/34901532123264108705208320000000000 : Rat) := by
  rw [terms_split 202 entries 50 25 26, s_50_25, s_75_26]
  decide +kernel
theorem s_0_101 : terms 202 entries 0 101 = (53266802198157671897111938485777801629005862802461/15133801629488416491764269723762180656000000000000 : Rat) := by
  rw [terms_split 202 entries 0 50 51, s_0_50, s_50_51]
  decide +kernel
theorem s_101_25 : terms 202 entries 101 25 = (44990450361870474043341399/386082367813120000000000000 : Rat) := by
  decide +kernel
theorem s_126_26 : terms 202 entries 126 26 = (10080294300583852838516841/145983426132152320000000000 : Rat) := by
  decide +kernel
theorem s_101_51 : terms 202 entries 101 51 = (255363378390549224849171527360297392183/1376016279847975243328055040000000000000 : Rat) := by
  rw [terms_split 202 entries 101 25 26, s_101_25, s_126_26]
  decide +kernel
theorem s_152_25 : terms 202 entries 152 25 = (4719502840271572019181/186746199278080000000000 : Rat) := by
  decide +kernel
theorem s_177_26 : terms 202 entries 177 26 = (486951785917188591970696671/48424251344122992640000000000 : Rat) := by
  decide +kernel
theorem s_152_51 : terms 202 entries 152 51 = (1235592462129955150576934399502119667/34974647630729523815743723520000000000 : Rat) := by
  rw [terms_split 202 entries 152 25 26, s_152_25, s_177_26]
  decide +kernel
theorem s_101_102 : terms 202 entries 101 102 = (5139735225939032742369669116730933621116641282936029331368267/23266207322202893308788294645348097357553167160960000000000000 : Rat) := by
  rw [terms_split 202 entries 101 51 51, s_101_51, s_152_51]
  decide +kernel
theorem s_0_203 : terms 202 entries 0 203 = (62695173108842552683188501748291116794744857184171603528449391837273502067361680577975398362089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [terms_split 202 entries 0 101 102, s_0_101, s_101_102]
  decide +kernel
theorem cesaro : cesLo 202 = (62695173108842552683188501748291116794744857184171603528449391837273502067361680577975398362089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat) := by
  rw [ces_terms_cap 202 700 (by decide), primes_eq, entries_eq]
  exact s_0_203
end FM06.Chunk0After16389Sum_202
namespace FM06.Lower.C0.Chunk0After16389.N202
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨202, (14903065/1048576 : Rat), (7451533/524288 : Rat), (27178300939563/5120000000000 : Rat), (849430209221/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (62695173108842552683188501748291116794744857184171603528449391837273502067361680577975398362089/16760575318201136423363670739859120409973272649513570546386110367839458069102158720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (322421743319/32000000000 : Rat)
theorem core_eq : coreData 202 = base := by
  unfold coreData; simp only [show 202<NP by decide,ite_true,FM06.Chunk0After16389Sum_202.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((593726250375+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,283051228000), (3,182930529524), (5,115037268328), (7,97979547595), (11,78868490745), (13,72783681471), (17,63988032980), (19,60667495699), (23,55373113397), (29,49585564256), (31,48039009172), (37,44175910702), (41,42082808106), (43,41147858094), (47,39458502182), (53,37287037348), (59,35454404685), (61,34901317348), (67,33398391079), (71,32500471899), (73,32079520034), (79,30910997267), (83,30202443956), (89,29229086061), (97,28071352177), (101,27542276414), (103,27292578690), (107,26805612994), (109,26574184038), (113,26127925144), (127,24726713834), (131,24366629603), (137,23856706753), (139,23695019503), (149,22926707284), (151,22781159203), (157,22365361395), (163,21968106586), (167,21718657624), (173,21353502916), (179,21009922789), (181,20900007406), (191,20367106036), (193,20266911474), (197,20069410595), (199,19972052640)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 23172 23428 593726250375 weights = [23184, 23220, 23226, 23250, 23280, 23310, 23322, 23370, 23400] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 23172≤q) (hi : q<23428) : sumDiv q (wList anchor) 0 ≤ 593726250375 ∨ Ankeny.Checker.checkGen q 202=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=593726250375) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q23184.fallback
    · exact Q23220.fallback
    · exact Q23226.fallback
    · exact Q23250.fallback
    · exact Q23280.fallback
    · exact Q23310.fallback
    · exact Q23322.fallback
    · exact Q23370.fallback
    · exact Q23400.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 23428 23684 593726250375 weights = [23430, 23436, 23460, 23478, 23490, 23520, 23550, 23562, 23580, 23640] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 23428≤q) (hi : q<23684) : sumDiv q (wList anchor) 0 ≤ 593726250375 ∨ Ankeny.Checker.checkGen q 202=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=593726250375) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q23430.fallback
    · exact Q23436.fallback
    · exact Q23460.fallback
    · exact Q23478.fallback
    · exact Q23490.fallback
    · exact Q23520.fallback
    · exact Q23550.fallback
    · exact Q23562.fallback
    · exact Q23580.fallback
    · exact Q23640.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 23684 23752 593726250375 weights = [23688, 23700, 23712, 23730] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 23684≤q) (hi : q<23752) : sumDiv q (wList anchor) 0 ≤ 593726250375 ∨ Ankeny.Checker.checkGen q 202=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=593726250375) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q23688.fallback
    · exact Q23700.fallback
    · exact Q23712.fallback
    · exact Q23730.fallback
theorem family (q : Nat) (lo : 23172≤q) (hi : q<23752) : sumDiv q (wList anchor) 0 ≤ 593726250375 ∨ Ankeny.Checker.checkGen q 202=true := by
  by_cases bound0 : q < 23428
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 23684
    · exact familyPart1 q (by omega) bound1
    · exact familyPart2 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨23172,23194,14848,14849⟩, ⟨23194,23216,14849,14850⟩, ⟨23216,23238,14850,14852⟩, ⟨23238,23260,14852,14853⟩, ⟨23260,23282,14853,14855⟩, ⟨23282,23304,14855,14856⟩, ⟨23304,23326,14856,14857⟩, ⟨23326,23348,14857,14859⟩, ⟨23348,23370,14859,14860⟩, ⟨23370,23392,14860,14862⟩, ⟨23392,23414,14862,14863⟩, ⟨23414,23436,14863,14864⟩, ⟨23436,23458,14864,14866⟩, ⟨23458,23480,14866,14867⟩, ⟨23480,23502,14867,14868⟩, ⟨23502,23524,14868,14870⟩, ⟨23524,23546,14870,14871⟩, ⟨23546,23568,14871,14873⟩, ⟨23568,23591,14873,14874⟩, ⟨23591,23614,14874,14876⟩, ⟨23614,23637,14876,14877⟩, ⟨23637,23660,14877,14878⟩, ⟨23660,23683,14878,14880⟩, ⟨23683,23706,14880,14881⟩, ⟨23706,23729,14881,14883⟩, ⟨23729,23752,14883,14884⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 23172 23752) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After16389.N202
