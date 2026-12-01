import FamilyRows
import Chunk0NextLift07
namespace FM06.Chunk0NextSum_137
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 137 entries 0 17 = (655743736201484071/319155200000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 137 entries 17 17 = (236095781543241735866293/351351523968000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 137 entries 0 34 = (43588583118221262646538639/15986494340544000000000000 : Rat) := by
  rw [terms_split 137 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 137 entries 34 17 = (614348362985623389297/2242025999360000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 137 entries 51 18 = (719340800285373332301/4482218785280000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 137 entries 34 35 = (12449887516880741619015735591/28653202131094768640000000000 : Rat) := by
  rw [terms_split 137 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 137 entries 0 69 = (589799978421305684506783203485864829749/186581177376828808828485504000000000000 : Rat) := by
  rw [terms_split 137 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem s_69_17 : terms 137 entries 69 17 = (2851319084564999032051/26818188750720000000000 : Rat) := by
  decide +kernel
theorem s_86_17 : terms 137 entries 86 17 = (265722359189656299/6116086835200000000 : Rat) := by
  decide +kernel
theorem s_69_34 : terms 137 entries 69 34 = (7004193516223005779953482191/46767327543963083520000000000 : Rat) := by
  rw [terms_split 137 entries 69 17 17, s_69_17, s_86_17]
  decide +kernel
theorem s_103_17 : terms 137 entries 103 17 = (3508945437666569287671/95217433646080000000000 : Rat) := by
  decide +kernel
theorem s_120_18 : terms 137 entries 120 18 = (4117405064421714561/501439180000000000000 : Rat) := by
  decide +kernel
theorem s_103_35 : terms 137 entries 103 35 = (98155632593242425684382007589/2178182109908520320000000000000 : Rat) := by
  rw [terms_split 137 entries 103 17 18, s_103_17, s_120_18]
  decide +kernel
theorem s_69_69 : terms 137 entries 69 69 = (113177951819954788214702167513934966930897023/580906456344048624917443535514240000000000000 : Rat) := by
  rw [terms_split 137 entries 69 34 35, s_69_34, s_103_35]
  decide +kernel
theorem s_0_138 : terms 137 entries 0 138 = (3457035915832023654895869204451655522401678197351185318986399312247/1030130498883002560135650492035628305303869108671466560000000000000 : Rat) := by
  rw [terms_split 137 entries 0 69 69, s_0_69, s_69_69]
  decide +kernel
theorem cesaro : cesLo 137 = (3457035915832023654895869204451655522401678197351185318986399312247/1030130498883002560135650492035628305303869108671466560000000000000 : Rat) := by
  rw [ces_terms_cap 137 700 (by decide), primes_eq, entries_eq]
  exact s_0_138
end FM06.Chunk0NextSum_137
namespace FM06.Lower.C0.Chunk0Next.N137
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨137, (12273267/1048576 : Rat), (3068317/262144 : Rat), (12594484266051/2560000000000 : Rat), (787263571443/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3457035915832023654895869204451655522401678197351185318986399312247/1030130498883002560135650492035628305303869108671466560000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1329218023431/160000000000 : Rat)
theorem core_eq : coreData 137 = base := by
  unfold coreData; simp only [show 137<NP by decide,ite_true,FM06.Chunk0NextSum_137.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((432856807019+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,245059446709), (3,156735476877), (5,99052417166), (7,83981083787), (11,67093984644), (13,61717569999), (17,53947276975), (19,51014533447), (23,46339573155), (29,41231930552), (31,39867667304), (37,36461649538), (41,34617364477), (43,33793906591), (47,32306574075), (53,30396023957), (59,28784927546), (61,28298956873), (67,26979154950), (71,26191180163), (73,25821924551), (79,24797457984), (83,24176680508), (89,23324473651), (97,22311784624), (101,21849373185), (103,21631203998), (107,21205941684), (109,21003902908), (113,20614476554), (127,19393137206), (131,19079648194), (137,18635976351)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 3933 4053 432856807019 weights = [3936, 3948, 3960, 3978, 3990, 3996, 4002, 4004, 4020, 4026, 4030, 4032, 4050] := by decide +kernel
theorem family (q : Nat) (lo : 3933≤q) (hi : q<4053) :
    sumDiv q (wList anchor) 0 ≤ 432856807019 ∨ Ankeny.Checker.checkGen q 137=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=432856807019) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q3936.fallback
    · exact Q3948.fallback
    · exact Q3960.fallback
    · exact Q3978.fallback
    · exact Q3990.fallback
    · exact Q3996.fallback
    · exact Q4002.fallback
    · exact Q4004.fallback
    · exact Q4020.fallback
    · exact Q4026.fallback
    · exact Q4030.fallback
    · exact Q4032.fallback
    · exact Q4050.fallback
def rowData : List FM06.LowerRows.Row := [⟨3933,3936,12228,12229⟩, ⟨3936,3939,12229,12230⟩, ⟨3939,3942,12230,12231⟩, ⟨3942,3945,12231,12232⟩, ⟨3945,3948,12232,12233⟩, ⟨3948,3951,12233,12234⟩, ⟨3951,3954,12234,12235⟩, ⟨3954,3957,12235,12236⟩, ⟨3957,3960,12236,12238⟩, ⟨3960,3963,12238,12239⟩, ⟨3963,3966,12239,12240⟩, ⟨3966,3969,12240,12241⟩, ⟨3969,3972,12241,12242⟩, ⟨3972,3975,12242,12243⟩, ⟨3975,3978,12243,12244⟩, ⟨3978,3981,12244,12245⟩, ⟨3981,3984,12245,12247⟩, ⟨3984,3987,12247,12248⟩, ⟨3987,3990,12248,12249⟩, ⟨3990,3993,12249,12250⟩, ⟨3993,3996,12250,12251⟩, ⟨3996,3999,12251,12252⟩, ⟨3999,4002,12252,12253⟩, ⟨4002,4005,12253,12254⟩, ⟨4005,4008,12254,12255⟩, ⟨4008,4011,12255,12257⟩, ⟨4011,4014,12257,12258⟩, ⟨4014,4017,12258,12259⟩, ⟨4017,4020,12259,12260⟩, ⟨4020,4023,12260,12261⟩, ⟨4023,4026,12261,12262⟩, ⟨4026,4029,12262,12263⟩, ⟨4029,4032,12263,12264⟩, ⟨4032,4035,12264,12265⟩, ⟨4035,4038,12265,12266⟩, ⟨4038,4041,12266,12268⟩, ⟨4041,4044,12268,12269⟩, ⟨4044,4047,12269,12270⟩, ⟨4047,4050,12270,12271⟩, ⟨4050,4053,12271,12272⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 3933 4053) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N137
namespace FM06.Chunk0NextSum_138
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 138 entries 0 17 = (27531646577664531/13395200000000000 : Rat) := by
  decide +kernel
theorem s_17_17 : terms 138 entries 17 17 = (6903678610575270898331/10258438656000000000000 : Rat) := by
  decide +kernel
theorem s_0_34 : terms 138 entries 0 34 = (2546928418750148096113001/933517917696000000000000 : Rat) := by
  rw [terms_split 138 entries 0 17 17, s_0_17, s_17_17]
  decide +kernel
theorem s_34_17 : terms 138 entries 34 17 = (413899348618717773971/1505594101760000000000 : Rat) := by
  decide +kernel
theorem s_51_18 : terms 138 entries 51 18 = (242888137506871832081/1504978570240000000000 : Rat) := by
  decide +kernel
theorem s_34_35 : terms 138 entries 34 35 = (1679009166313320747660308787/3848313278920757248000000000 : Rat) := by
  rw [terms_split 138 entries 34 17 18, s_34_17, s_51_18]
  decide +kernel
theorem s_0_69 : terms 138 entries 0 69 = (8619804501790983794144162173128560429/2723812808420858523043584000000000000 : Rat) := by
  rw [terms_split 138 entries 0 34 35, s_0_34, s_34_35]
  decide +kernel
theorem s_69_17 : terms 138 entries 69 17 = (618342181906371983723/5762974283366400000000 : Rat) := by
  decide +kernel
theorem s_86_18 : terms 138 entries 86 18 = (2351267886594388857719/42303677992960000000000 : Rat) := by
  decide +kernel
theorem s_69_35 : terms 138 entries 69 35 = (1053743973881734714137936840463/6469594099366338385920000000000 : Rat) := by
  rw [terms_split 138 entries 69 17 18, s_69_17, s_86_18]
  decide +kernel
theorem s_104_17 : terms 138 entries 104 17 = (4102130660591488469/155198141440000000000 : Rat) := by
  decide +kernel
theorem s_121_18 : terms 138 entries 121 18 = (13631640553804551015459/1476236945920000000000000 : Rat) := by
  decide +kernel
theorem s_104_35 : terms 138 entries 104 35 = (69389623954525897391613095321/1945560719529940480000000000000 : Rat) := by
  rw [terms_split 138 entries 104 17 18, s_104_17, s_121_18]
  decide +kernel
theorem s_69_70 : terms 138 entries 69 70 = (10610757412190627002666500426544891298427631991/53443393983652473492404805267310080000000000000 : Rat) := by
  rw [terms_split 138 entries 69 35 35, s_69_35, s_104_35]
  decide +kernel
theorem s_0_139 : terms 138 entries 0 139 = (27715881170609610667743819393905309462074629298729288705666958942851/8241043991064020481085203936285026442430952869371732480000000000000 : Rat) := by
  rw [terms_split 138 entries 0 69 70, s_0_69, s_69_70]
  decide +kernel
theorem cesaro : cesLo 138 = (27715881170609610667743819393905309462074629298729288705666958942851/8241043991064020481085203936285026442430952869371732480000000000000 : Rat) := by
  rw [ces_terms_cap 138 700 (by decide), primes_eq, entries_eq]
  exact s_0_139
end FM06.Chunk0NextSum_138
namespace FM06.Lower.C0.Chunk0Next.N138
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨138, (6158989/524288 : Rat), (12317979/1048576 : Rat), (50454183254037/10240000000000 : Rat), (9855686477/2000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (27715881170609610667743819393905309462074629298729288705666958942851/8241043991064020481085203936285026442430952869371732480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1330950891383/160000000000 : Rat)
theorem core_eq : coreData 138 = base := by
  unfold coreData; simp only [show 138<NP by decide,ite_true,FM06.Chunk0NextSum_138.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((437131391412+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,245724674517), (3,157198301402), (5,99333157676), (7,84227539812), (11,67301916074), (13,61913187375), (17,54125022357), (19,51185501744), (23,46499690075), (29,41380097211), (31,40012620794), (37,36598530298), (41,34749838322), (43,33924403383), (47,32433483243), (53,30518288645), (59,28903240122), (61,28416069447), (67,27092991403), (71,26303045753), (73,25932862730), (79,24905808405), (83,24283452024), (89,23429063101), (97,22413757039), (101,21950140739), (103,21731402191), (107,21305022844), (109,21102452196), (113,20711996361), (127,19487392175), (131,19173055934), (137,18728178720)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4053 4098 437131391412 weights = [4056, 4060, 4070, 4074, 4080, 4092] := by decide +kernel
theorem family (q : Nat) (lo : 4053≤q) (hi : q<4098) :
    sumDiv q (wList anchor) 0 ≤ 437131391412 ∨ Ankeny.Checker.checkGen q 138=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=437131391412) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4056.fallback
    · exact Q4060.fallback
    · exact Q4070.fallback
    · exact Q4074.fallback
    · exact Q4080.fallback
    · exact Q4092.fallback
def rowData : List FM06.LowerRows.Row := [⟨4053,4056,12272,12273⟩, ⟨4056,4059,12273,12274⟩, ⟨4059,4062,12274,12275⟩, ⟨4062,4065,12275,12276⟩, ⟨4065,4068,12276,12277⟩, ⟨4068,4071,12277,12278⟩, ⟨4071,4074,12278,12280⟩, ⟨4074,4077,12280,12281⟩, ⟨4077,4080,12281,12282⟩, ⟨4080,4083,12282,12283⟩, ⟨4083,4086,12283,12284⟩, ⟨4086,4089,12284,12285⟩, ⟨4089,4092,12285,12286⟩, ⟨4092,4095,12286,12287⟩, ⟨4095,4098,12287,12288⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4053 4098) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N138
