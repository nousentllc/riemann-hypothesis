import FamilyRows
import Chunk0After4098Lift00
namespace FM06.Chunk0After4098Sum_138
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
end FM06.Chunk0After4098Sum_138
namespace FM06.Lower.C0.Chunk0After4098.N138
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨138, (6158989/524288 : Rat), (12317979/1048576 : Rat), (50454183254037/10240000000000 : Rat), (9855686477/2000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (27715881170609610667743819393905309462074629298729288705666958942851/8241043991064020481085203936285026442430952869371732480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (667045857273/80000000000 : Rat)
theorem core_eq : coreData 138 = base := by
  unfold coreData; simp only [show 138<NP by decide,ite_true,FM06.Chunk0After4098Sum_138.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((435402523121+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,245724674517), (3,157198301402), (5,99333157676), (7,84227539812), (11,67301916074), (13,61913187375), (17,54125022357), (19,51185501744), (23,46499690075), (29,41380097211), (31,40012620794), (37,36598530298), (41,34749838322), (43,33924403383), (47,32433483243), (53,30518288645), (59,28903240122), (61,28416069447), (67,27092991403), (71,26303045753), (73,25932862730), (79,24905808405), (83,24283452024), (89,23429063101), (97,22413757039), (101,21950140739), (103,21731402191), (107,21305022844), (109,21102452196), (113,20711996361), (127,19487392175), (131,19173055934), (137,18728178720)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4098 4178 435402523121 weights = [4104, 4110, 4116, 4128, 4130, 4134, 4140, 4158, 4170, 4176] := by decide +kernel
theorem family (q : Nat) (lo : 4098≤q) (hi : q<4178) :
    sumDiv q (wList anchor) 0 ≤ 435402523121 ∨ Ankeny.Checker.checkGen q 138=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=435402523121) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4104.fallback
    · exact Q4110.fallback
    · exact Q4116.fallback
    · exact Q4128.fallback
    · exact Q4130.fallback
    · exact Q4134.fallback
    · exact Q4140.fallback
    · exact Q4158.fallback
    · exact Q4170.fallback
    · exact Q4176.fallback
def rowData : List FM06.LowerRows.Row := [⟨4098,4102,12288,12290⟩, ⟨4102,4106,12290,12291⟩, ⟨4106,4110,12291,12293⟩, ⟨4110,4114,12293,12294⟩, ⟨4114,4118,12294,12295⟩, ⟨4118,4122,12295,12297⟩, ⟨4122,4126,12297,12298⟩, ⟨4126,4130,12298,12300⟩, ⟨4130,4134,12300,12301⟩, ⟨4134,4138,12301,12303⟩, ⟨4138,4142,12303,12304⟩, ⟨4142,4146,12304,12305⟩, ⟨4146,4150,12305,12307⟩, ⟨4150,4154,12307,12308⟩, ⟨4154,4158,12308,12310⟩, ⟨4158,4162,12310,12311⟩, ⟨4162,4166,12311,12313⟩, ⟨4166,4170,12313,12314⟩, ⟨4170,4174,12314,12315⟩, ⟨4174,4178,12315,12317⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4098 4178) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N138
namespace FM06.Chunk0After4098Sum_139
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 139 entries 0 17 = (665775299526413417/323814400000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 139 entries 17 18 = (120129021293225978059273/178240371648000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 139 entries 0 35 = (88560894657317693338719791/32439747639936000000000000 : Rat) := by
  rw [terms_split 139 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_17 : terms 139 entries 35 17 = (78418710358816241577/284344538240000000000 : Rat) := by
  decide +kernel
theorem s_52_18 : terms 139 entries 52 18 = (147597604951171532037/909530527232000000000 : Rat) := by
  decide +kernel
theorem s_35_35 : terms 139 entries 35 35 = (6367624988909534797944448107/14535748526358295040000000000 : Rat) := by
  rw [terms_split 139 entries 35 17 18, s_35_17, s_52_18]
  decide +kernel
theorem s_0_70 : terms 139 entries 0 70 = (599733042825850079085111176405876509453/189304990185249667351529088000000000000 : Rat) := by
  rw [terms_split 139 entries 0 35 35, s_0_35, s_35_35]
  decide +kernel
theorem s_70_17 : terms 139 entries 70 17 = (23565110966457906522817/217677561246720000000000 : Rat) := by
  decide +kernel
theorem s_87_18 : terms 139 entries 87 18 = (3613476272132126423439/63915339576320000000000 : Rat) := by
  decide +kernel
theorem s_70_35 : terms 139 entries 70 35 = (25168711404215091099180300713/152729887875665936760000000000 : Rat) := by
  rw [terms_split 139 entries 70 17 18, s_70_17, s_87_18]
  decide +kernel
theorem s_105_17 : terms 139 entries 105 17 = (61350958260914095581/2063460506624000000000 : Rat) := by
  decide +kernel
theorem s_122_18 : terms 139 entries 122 18 = (1556467530854090170473/202763770240000000000000 : Rat) := by
  decide +kernel
theorem s_105_35 : terms 139 entries 105 35 = (54980682626249869686341046591/1469744239210118080000000000000 : Rat) := by
  rw [terms_split 139 entries 105 17 18, s_105_17, s_122_18]
  decide +kernel
theorem s_70_70 : terms 139 entries 70 70 = (8163446418619037511292652165112791712875001911/40372998715911379431762325718239680000000000000 : Rat) := by
  rw [terms_split 139 entries 70 35 35, s_70_35, s_105_35]
  decide +kernel
theorem s_0_140 : terms 139 entries 0 140 = (965167959834088654632855376159712739745089595538096143288746755501041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [terms_split 139 entries 0 70 70, s_0_70, s_70_70]
  decide +kernel
theorem cesaro : cesLo 139 = (965167959834088654632855376159712739745089595538096143288746755501041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat) := by
  rw [ces_terms_cap 139 700 (by decide), primes_eq, entries_eq]
  exact s_0_140
end FM06.Chunk0After4098Sum_139
namespace FM06.Lower.C0.Chunk0After4098.N139
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨139, (386329/32768 : Rat), (12362529/1048576 : Rat), (50523497972067/10240000000000 : Rat), (78953796063/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (965167959834088654632855376159712739745089595538096143288746755501041/286376278689474711717710836785904668874475612210667703680000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (669428550707/80000000000 : Rat)
theorem core_eq : coreData 139 = base := by
  unfold coreData; simp only [show 139<NP by decide,ite_true,FM06.Chunk0After4098Sum_139.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((438003620410+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,246360102450), (3,157635283794), (5,99600341742), (7,84461274955), (11,67498159082), (13,62097474945), (17,54291990459), (19,51345914096), (23,46649622883), (29,41518515164), (31,40147948664), (37,36726105168), (41,34873188948), (43,34045860452), (47,32551507599), (53,30631876250), (59,29013057961), (61,28524744380), (67,27198547371), (71,26406727948), (73,26035663655), (79,25006152538), (83,24382298537), (89,23525841693), (97,22508058453), (101,22043302989), (103,21824025824), (107,21396591524), (109,21193518446), (113,20802090744), (127,19574408639), (131,19259274619), (137,18813262862), (139,18671897704)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4178 4306 438003620410 weights = [4180, 4182, 4186, 4200, 4212, 4218, 4224, 4230, 4242, 4260, 4270, 4278, 4284, 4290] := by decide +kernel
theorem family (q : Nat) (lo : 4178≤q) (hi : q<4306) :
    sumDiv q (wList anchor) 0 ≤ 438003620410 ∨ Ankeny.Checker.checkGen q 139=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=438003620410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4180.fallback
    · exact Q4182.fallback
    · exact Q4186.fallback
    · exact Q4200.fallback
    · exact Q4212.fallback
    · exact Q4218.fallback
    · exact Q4224.fallback
    · exact Q4230.fallback
    · exact Q4242.fallback
    · exact Q4260.fallback
    · exact Q4270.fallback
    · exact Q4278.fallback
    · exact Q4284.fallback
    · exact Q4290.fallback
def rowData : List FM06.LowerRows.Row := [⟨4178,4182,12317,12318⟩, ⟨4182,4186,12318,12320⟩, ⟨4186,4190,12320,12321⟩, ⟨4190,4194,12321,12322⟩, ⟨4194,4198,12322,12324⟩, ⟨4198,4202,12324,12325⟩, ⟨4202,4206,12325,12327⟩, ⟨4206,4210,12327,12328⟩, ⟨4210,4214,12328,12329⟩, ⟨4214,4218,12329,12331⟩, ⟨4218,4222,12331,12332⟩, ⟨4222,4226,12332,12334⟩, ⟨4226,4230,12334,12335⟩, ⟨4230,4234,12335,12336⟩, ⟨4234,4238,12336,12338⟩, ⟨4238,4242,12338,12339⟩, ⟨4242,4246,12339,12341⟩, ⟨4246,4250,12341,12342⟩, ⟨4250,4254,12342,12343⟩, ⟨4254,4258,12343,12345⟩, ⟨4258,4262,12345,12346⟩, ⟨4262,4266,12346,12348⟩, ⟨4266,4270,12348,12349⟩, ⟨4270,4274,12349,12350⟩, ⟨4274,4278,12350,12352⟩, ⟨4278,4282,12352,12353⟩, ⟨4282,4286,12353,12354⟩, ⟨4286,4290,12354,12356⟩, ⟨4290,4294,12356,12357⟩, ⟨4294,4298,12357,12359⟩, ⟨4298,4302,12359,12360⟩, ⟨4302,4306,12360,12361⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4178 4306) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N139
namespace FM06.Chunk0After4098Sum_140
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_17 : terms 140 entries 0 17 = (9582729731269687/4659200000000000 : Rat) := by
  decide +kernel
theorem s_17_18 : terms 140 entries 17 18 = (96935669243222826497869/143618141184000000000000 : Rat) := by
  decide +kernel
theorem s_0_35 : terms 140 entries 0 35 = (5100157649586015849230917/1867035835392000000000000 : Rat) := by
  rw [terms_split 140 entries 0 17 18, s_0_17, s_17_18]
  decide +kernel
theorem s_35_17 : terms 140 entries 35 17 = (181100097946566629793/654606131200000000000 : Rat) := by
  decide +kernel
theorem s_52_18 : terms 140 entries 52 18 = (747311636991099824127/4580369561600000000000 : Rat) := by
  decide +kernel
theorem s_35_35 : terms 140 entries 35 35 = (3679408916653781024092993293/8365898432436428800000000000 : Rat) := by
  rw [terms_split 140 entries 35 17 18, s_35_17, s_52_18]
  decide +kernel
theorem s_0_70 : terms 140 entries 0 70 = (17277130715089207896407861796168067123/5447625616841717046087168000000000000 : Rat) := by
  rw [terms_split 140 entries 0 35 35, s_0_35, s_35_35]
  decide +kernel
theorem s_70_17 : terms 140 entries 70 17 = (47884780222853727312043/438487173734400000000000 : Rat) := by
  decide +kernel
theorem s_87_18 : terms 140 entries 87 18 = (7400101428745339120599/128750324326400000000000 : Rat) := by
  decide +kernel
theorem s_70_35 : terms 140 entries 70 35 = (3281958197833859178976346461139/19690068998071464652800000000000 : Rat) := by
  rw [terms_split 140 entries 70 17 18, s_70_17, s_87_18]
  decide +kernel
theorem s_105_18 : terms 140 entries 105 18 = (317766139984506128547/10391527731200000000000 : Rat) := by
  decide +kernel
theorem s_123_18 : terms 140 entries 123 18 = (24981485603337444000447/2838692783360000000000000 : Rat) := by
  decide +kernel
theorem s_105_36 : terms 140 entries 105 36 = (3241172569151327293309245112371/82305677395766612480000000000000 : Rat) := by
  rw [terms_split 140 entries 105 18 18, s_105_18, s_123_18]
  decide +kernel
theorem s_70_71 : terms 140 entries 70 71 = (116469972160488065529730534036334061598096290079/565221982022759312044672560055355520000000000000 : Rat) := by
  rw [terms_split 140 entries 70 35 36, s_70_35, s_105_36]
  decide +kernel
theorem s_0_141 : terms 140 entries 0 141 = (3869009996422370317323601840913829297941119245164221103461867591903339/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat) := by
  rw [terms_split 140 entries 0 70 71, s_0_70, s_70_71]
  decide +kernel
theorem cesaro : cesLo 140 = (3869009996422370317323601840913829297941119245164221103461867591903339/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat) := by
  rw [ces_terms_cap 140 700 (by decide), primes_eq, entries_eq]
  exact s_0_141
end FM06.Chunk0After4098Sum_140
namespace FM06.Lower.C0.Chunk0After4098.N140
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨140, (6203459/524288 : Rat), (12406919/1048576 : Rat), (505997441619/102400000000 : Rat), (790729307347/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3869009996422370317323601840913829297941119245164221103461867591903339/1145505114757898846870843347143618675497902448842670814720000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (671811244141/80000000000 : Rat)
theorem core_eq : coreData 140 = base := by
  unfold coreData; simp only [show 140<NP by decide,ite_true,FM06.Chunk0After4098Sum_140.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((440602520410+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,247024279486), (3,158098035053), (5,99880759867), (7,84707559329), (11,67706082055), (13,62293134138), (17,54469848505), (19,51517021141), (23,46809919166), (29,41666904201), (31,40293135698), (37,36863246839), (41,35005938106), (43,34176638916), (47,32678709753), (53,30754448097), (59,29131689389), (61,28642179240), (67,27312715406), (71,26518930544), (73,26146941361), (79,25114849377), (83,24489420585), (89,23630787240), (97,22610393444), (101,22144436016), (103,21924590879), (107,21496042153), (109,21292438453), (113,20899983647), (127,19669043964), (131,19353064537), (137,18905849970), (139,18764102330)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 4306 4434 440602520410 weights = [4320, 4326, 4332, 4340, 4350, 4356, 4368, 4370, 4380, 4386, 4410, 4416, 4420, 4422] := by decide +kernel
theorem family (q : Nat) (lo : 4306≤q) (hi : q<4434) :
    sumDiv q (wList anchor) 0 ≤ 440602520410 ∨ Ankeny.Checker.checkGen q 140=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=440602520410) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q4320.fallback
    · exact Q4326.fallback
    · exact Q4332.fallback
    · exact Q4340.fallback
    · exact Q4350.fallback
    · exact Q4356.fallback
    · exact Q4368.fallback
    · exact Q4370.fallback
    · exact Q4380.fallback
    · exact Q4386.fallback
    · exact Q4410.fallback
    · exact Q4416.fallback
    · exact Q4420.fallback
    · exact Q4422.fallback
def rowData : List FM06.LowerRows.Row := [⟨4306,4310,12361,12363⟩, ⟨4310,4314,12363,12364⟩, ⟨4314,4318,12364,12365⟩, ⟨4318,4322,12365,12367⟩, ⟨4322,4326,12367,12368⟩, ⟨4326,4330,12368,12370⟩, ⟨4330,4334,12370,12371⟩, ⟨4334,4338,12371,12372⟩, ⟨4338,4342,12372,12374⟩, ⟨4342,4346,12374,12375⟩, ⟨4346,4350,12375,12376⟩, ⟨4350,4354,12376,12378⟩, ⟨4354,4358,12378,12379⟩, ⟨4358,4362,12379,12380⟩, ⟨4362,4366,12380,12382⟩, ⟨4366,4370,12382,12383⟩, ⟨4370,4374,12383,12385⟩, ⟨4374,4378,12385,12386⟩, ⟨4378,4382,12386,12387⟩, ⟨4382,4386,12387,12389⟩, ⟨4386,4390,12389,12390⟩, ⟨4390,4394,12390,12391⟩, ⟨4394,4398,12391,12393⟩, ⟨4398,4402,12393,12394⟩, ⟨4402,4406,12394,12395⟩, ⟨4406,4410,12395,12397⟩, ⟨4410,4414,12397,12398⟩, ⟨4414,4418,12398,12399⟩, ⟨4418,4422,12399,12401⟩, ⟨4422,4426,12401,12402⟩, ⟨4426,4430,12402,12403⟩, ⟨4430,4434,12403,12405⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 4306 4434) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After4098.N140
