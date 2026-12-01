import FamilyRows
import Chunk0After10245Lift03
namespace FM06.Chunk0After10245Sum_179
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 179 entries 0 22 = (159407941229708831713/67345241600000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 179 entries 22 23 = (58322545284292926850742107/92709837416832000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 179 entries 0 45 = (8164468495659856908244154528981/2725020251192942976000000000000 : Rat) := by
  rw [terms_split 179 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_22 : terms 179 entries 45 22 = (1026498000438195311181/4282987358720000000000 : Rat) := by
  decide +kernel
theorem s_67_23 : terms 179 entries 67 23 = (42315241073758398298855763/208942466088885120000000000 : Rat) := by
  decide +kernel
theorem s_45_45 : terms 179 entries 45 45 = (3454213217937871385212452345787193/7811609121495087716989440000000000 : Rat) := by
  rw [terms_split 179 entries 45 22 23, s_45_22, s_67_23]
  decide +kernel
theorem s_0_90 : terms 179 entries 0 90 = (7605750110534182271765280811392993866844381862141/2212065319325039544371382488968811136000000000000 : Rat) := by
  rw [terms_split 179 entries 0 45 45, s_0_45, s_45_45]
  decide +kernel
theorem s_90_22 : terms 179 entries 90 22 = (512408061099969989895507/5393039543313920000000000 : Rat) := by
  decide +kernel
theorem s_112_23 : terms 179 entries 112 23 = (14311926577611208891449/296134607120000000000000 : Rat) := by
  decide +kernel
theorem s_90_45 : terms 179 entries 90 45 = (1998311328849714350771278784577693/13940866326308414123840000000000000 : Rat) := by
  rw [terms_split 179 entries 90 22 23, s_90_22, s_112_23]
  decide +kernel
theorem s_135_22 : terms 179 entries 135 22 = (1334253256961367586749/49083055233920000000000 : Rat) := by
  decide +kernel
theorem s_157_23 : terms 179 entries 157 23 = (1410136951899880086777/132386414537728000000000 : Rat) := by
  decide +kernel
theorem s_135_45 : terms 179 entries 135 45 = (10730221485330601051237627069101/283603775182259649428480000000000 : Rat) := by
  rw [terms_split 179 entries 135 22 23, s_135_22, s_157_23]
  decide +kernel
theorem s_90_90 : terms 179 entries 90 90 = (1563192257834177179700733220493063706487676599766661/8627972938748920803829030471923774039680000000000000 : Rat) := by
  rw [terms_split 179 entries 90 45 45, s_90_45, s_135_45]
  decide +kernel
theorem s_0_180 : terms 179 entries 0 180 = (115962225897023942009935535701041698271397824104845465297838015542624476699087204223/32038367053007881915568878796555394826581388020652809774537455610479040000000000000 : Rat) := by
  rw [terms_split 179 entries 0 90 90, s_0_90, s_90_90]
  decide +kernel
theorem cesaro : cesLo 179 = (115962225897023942009935535701041698271397824104845465297838015542624476699087204223/32038367053007881915568878796555394826581388020652809774537455610479040000000000000 : Rat) := by
  rw [ces_terms_cap 179 700 (by decide), primes_eq, entries_eq]
  exact s_0_180
end FM06.Chunk0After10245Sum_179
namespace FM06.Lower.C0.Chunk0After10245.N179
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨179, (7014495/524288 : Rat), (14028991/1048576 : Rat), (53115868426389/10240000000000 : Rat), (51877734313/10000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (115962225897023942009935535701041698271397824104845465297838015542624476699087204223/32038367053007881915568878796555394826581388020652809774537455610479040000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1518100630199/160000000000 : Rat)
theorem core_eq : coreData 179 = base := by
  unfold coreData; simp only [show 179<NP by decide,ite_true,FM06.Chunk0After10245Sum_179.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((537979481418+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,270570513566), (3,174358635451), (5,109793020734), (7,93391579956), (11,75013933052), (13,69162318605), (17,60703735223), (19,57510503822), (23,52419210249), (29,46854198247), (31,45367219185), (37,41653346642), (41,39641356023), (43,38742728249), (47,37119137384), (53,35032501120), (59,33271810583), (61,32740492841), (67,31296944545), (71,30434636391), (73,30030422099), (79,28908506531), (83,28228330905), (89,27294113451), (97,26183194464), (101,25675615508), (103,25436089178), (107,24969002700), (109,24747044320), (113,24319089292), (127,22975744622), (131,22630636096), (137,22141999060), (139,21987079995), (149,21251078709), (151,21111680149), (157,20713493206), (163,20333142724), (167,20094338886), (173,19744834847), (179,19416034328)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 12852 13108 537979481418 weights = [12852, 12870, 12894, 12900, 12930, 12936, 12948, 12960, 12978, 12990, 13020, 13050, 13062, 13080, 13090, 13104] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 12852≤q) (hi : q<13108) : sumDiv q (wList anchor) 0 ≤ 537979481418 ∨ Ankeny.Checker.checkGen q 179=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=537979481418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q12852.fallback
    · exact Q12870.fallback
    · exact Q12894.fallback
    · exact Q12900.fallback
    · exact Q12930.fallback
    · exact Q12936.fallback
    · exact Q12948.fallback
    · exact Q12960.fallback
    · exact Q12978.fallback
    · exact Q12990.fallback
    · exact Q13020.fallback
    · exact Q13050.fallback
    · exact Q13062.fallback
    · exact Q13080.fallback
    · exact Q13090.fallback
    · exact Q13104.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 13108 13200 537979481418 weights = [13110, 13140, 13146, 13158, 13170, 13188] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 13108≤q) (hi : q<13200) : sumDiv q (wList anchor) 0 ≤ 537979481418 ∨ Ankeny.Checker.checkGen q 179=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=537979481418) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13110.fallback
    · exact Q13140.fallback
    · exact Q13146.fallback
    · exact Q13158.fallback
    · exact Q13170.fallback
    · exact Q13188.fallback
theorem family (q : Nat) (lo : 12852≤q) (hi : q<13200) : sumDiv q (wList anchor) 0 ≤ 537979481418 ∨ Ankeny.Checker.checkGen q 179=true := by
  by_cases bound0 : q < 13108
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨12852,12864,13977,13978⟩, ⟨12864,12876,13978,13980⟩, ⟨12876,12888,13980,13981⟩, ⟨12888,12900,13981,13982⟩, ⟨12900,12912,13982,13984⟩, ⟨12912,12924,13984,13985⟩, ⟨12924,12936,13985,13986⟩, ⟨12936,12948,13986,13988⟩, ⟨12948,12960,13988,13989⟩, ⟨12960,12972,13989,13991⟩, ⟨12972,12984,13991,13992⟩, ⟨12984,12996,13992,13993⟩, ⟨12996,13008,13993,13995⟩, ⟨13008,13020,13995,13996⟩, ⟨13020,13032,13996,13997⟩, ⟨13032,13044,13997,13999⟩, ⟨13044,13056,13999,14000⟩, ⟨13056,13068,14000,14001⟩, ⟨13068,13080,14001,14003⟩, ⟨13080,13092,14003,14004⟩, ⟨13092,13104,14004,14005⟩, ⟨13104,13116,14005,14007⟩, ⟨13116,13128,14007,14008⟩, ⟨13128,13140,14008,14010⟩, ⟨13140,13152,14010,14011⟩, ⟨13152,13164,14011,14012⟩, ⟨13164,13176,14012,14014⟩, ⟨13176,13188,14014,14015⟩, ⟨13188,13200,14015,14016⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 12852 13200) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N179
namespace FM06.Chunk0After10245Sum_180
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 180 entries 0 22 = (7126176746595174157/3009843200000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 180 entries 22 23 = (2609734835980116861524099/4143456420864000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 180 entries 0 45 = (365057572722357170720328314677/121788614578455552000000000000 : Rat) := by
  rw [terms_split 180 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_22 : terms 180 entries 45 22 = (229938903670073453047/957092147200000000000 : Rat) := by
  decide +kernel
theorem s_67_23 : terms 180 entries 67 23 = (75961904115079651065241883/373528430996889600000000000 : Rat) := by
  decide +kernel
theorem s_45_45 : terms 180 entries 45 45 = (1548742771757124763110173865981287/3491221953740821326028800000000000 : Rat) := by
  rw [terms_split 180 entries 45 22 23, s_45_22, s_67_23]
  decide +kernel
theorem s_0_90 : terms 180 entries 0 90 = (170098150202093469574713400057608810228388119701/49431627247486917192656591932263936000000000000 : Rat) := by
  rw [terms_split 180 entries 0 45 45, s_0_45, s_45_45]
  decide +kernel
theorem s_90_22 : terms 180 entries 90 22 = (138446261989106454309461/1446178201559040000000000 : Rat) := by
  decide +kernel
theorem s_112_23 : terms 180 entries 112 23 = (1295007201164841622921/26470132480000000000000 : Rat) := by
  decide +kernel
theorem s_90_45 : terms 180 entries 90 45 = (540771687636622338947217264979691/3738332869624602670080000000000000 : Rat) := by
  rw [terms_split 180 entries 90 22 23, s_90_22, s_112_23]
  decide +kernel
theorem s_135_23 : terms 180 entries 135 23 = (131900555017992446074097/4132848092098560000000000 : Rat) := by
  decide +kernel
theorem s_158_23 : terms 180 entries 158 23 = (374963104136717206627/50593534218240000000000 : Rat) := by
  decide +kernel
theorem s_135_46 : terms 180 entries 135 46 = (4461252600502622578892874388877/113441510072903859771392000000000 : Rat) := by
  rw [terms_split 180 entries 135 23 23, s_135_23, s_158_23]
  decide +kernel
theorem s_90_91 : terms 180 entries 90 91 = (38097462932777491653933353668095675526718004613028789/207071350529974099291896731326170576952320000000000000 : Rat) := by
  rw [terms_split 180 entries 90 45 46, s_90_45, s_135_46]
  decide +kernel
theorem s_0_181 : terms 180 entries 0 181 = (1858256874587634625957508601811954863007327797357887138406738391262398735894299210943/512613872848126110649102060744886317225302208330444956392599289767664640000000000000 : Rat) := by
  rw [terms_split 180 entries 0 90 91, s_0_90, s_90_91]
  decide +kernel
theorem cesaro : cesLo 180 = (1858256874587634625957508601811954863007327797357887138406738391262398735894299210943/512613872848126110649102060744886317225302208330444956392599289767664640000000000000 : Rat) := by
  rw [ces_terms_cap 180 700 (by decide), primes_eq, entries_eq]
  exact s_0_181
end FM06.Chunk0After10245Sum_180
namespace FM06.Lower.C0.Chunk0After10245.N180
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨180, (14068123/1048576 : Rat), (3517031/262144 : Rat), (53171320200813/10240000000000 : Rat), (103863772873/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1858256874587634625957508601811954863007327797357887138406738391262398735894299210943/512613872848126110649102060744886317225302208330444956392599289767664640000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (304443238317/32000000000 : Rat)
theorem core_eq : coreData 180 = base := by
  unfold coreData; simp only [show 180<NP by decide,ite_true,FM06.Chunk0After10245Sum_180.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((540492744456+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,271124852346), (3,174738548010), (5,110025791811), (7,93595071036), (11,75184701198), (13,69322681629), (17,60849057832), (19,57650145601), (23,52549789164), (29,46974845909), (31,45485208006), (37,41764675398), (41,39749064532), (43,38848815567), (47,37222289306), (53,35131866611), (59,33367964736), (61,32835675213), (67,31389476295), (71,30525578419), (73,30120616933), (79,28996620690), (83,28315178179), (89,27379213312), (97,26266204229), (101,25757665501), (103,25517685053), (107,25049711000), (109,24827329776), (113,24398557502), (127,23052629068), (131,22706851852), (137,22217264361), (139,22062043082), (149,21324599001), (151,21184925838), (157,20785952495), (163,20404847144), (167,20165567947), (173,19815365003), (179,19485904477)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 13200 13456 540492744456 weights = [13200, 13224, 13230, 13260, 13266, 13272, 13290, 13320, 13332, 13338, 13350, 13356, 13380, 13398, 13410, 13416, 13440] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 13200≤q) (hi : q<13456) : sumDiv q (wList anchor) 0 ≤ 540492744456 ∨ Ankeny.Checker.checkGen q 180=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=540492744456) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13200.fallback
    · exact Q13224.fallback
    · exact Q13230.fallback
    · exact Q13260.fallback
    · exact Q13266.fallback
    · exact Q13272.fallback
    · exact Q13290.fallback
    · exact Q13320.fallback
    · exact Q13332.fallback
    · exact Q13338.fallback
    · exact Q13350.fallback
    · exact Q13356.fallback
    · exact Q13380.fallback
    · exact Q13398.fallback
    · exact Q13410.fallback
    · exact Q13416.fallback
    · exact Q13440.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 13456 13541 540492744456 weights = [13464, 13470, 13482, 13500, 13524, 13530] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 13456≤q) (hi : q<13541) : sumDiv q (wList anchor) 0 ≤ 540492744456 ∨ Ankeny.Checker.checkGen q 180=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=540492744456) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13464.fallback
    · exact Q13470.fallback
    · exact Q13482.fallback
    · exact Q13500.fallback
    · exact Q13524.fallback
    · exact Q13530.fallback
theorem family (q : Nat) (lo : 13200≤q) (hi : q<13541) : sumDiv q (wList anchor) 0 ≤ 540492744456 ∨ Ankeny.Checker.checkGen q 180=true := by
  by_cases bound0 : q < 13456
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨13200,13212,14016,14018⟩, ⟨13212,13224,14018,14019⟩, ⟨13224,13236,14019,14020⟩, ⟨13236,13248,14020,14022⟩, ⟨13248,13260,14022,14023⟩, ⟨13260,13272,14023,14024⟩, ⟨13272,13284,14024,14026⟩, ⟨13284,13296,14026,14027⟩, ⟨13296,13308,14027,14028⟩, ⟨13308,13320,14028,14030⟩, ⟨13320,13333,14030,14031⟩, ⟨13333,13346,14031,14033⟩, ⟨13346,13359,14033,14034⟩, ⟨13359,13372,14034,14035⟩, ⟨13372,13385,14035,14037⟩, ⟨13385,13398,14037,14038⟩, ⟨13398,13411,14038,14040⟩, ⟨13411,13424,14040,14041⟩, ⟨13424,13437,14041,14043⟩, ⟨13437,13450,14043,14044⟩, ⟨13450,13463,14044,14045⟩, ⟨13463,13476,14045,14047⟩, ⟨13476,13489,14047,14048⟩, ⟨13489,13502,14048,14050⟩, ⟨13502,13515,14050,14051⟩, ⟨13515,13528,14051,14053⟩, ⟨13528,13541,14053,14054⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 13200 13541) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N180
namespace FM06.Chunk0After10245Sum_181
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_22 : terms 181 entries 0 22 = (20158751545884250669/8512212800000000000 : Rat) := by
  decide +kernel
theorem s_22_23 : terms 181 entries 22 23 = (14778880583703082979460587/23436425380512000000000000 : Rat) := by
  decide +kernel
theorem s_0_45 : terms 181 entries 0 45 = (2065780569211553943542654907871/688866851209389216000000000000 : Rat) := by
  rw [terms_split 181 entries 0 22 23, s_0_22, s_22_23]
  decide +kernel
theorem s_45_23 : terms 181 entries 45 23 = (162691478144210081713071/580332823454720000000000 : Rat) := by
  decide +kernel
theorem s_68_23 : terms 181 entries 68 23 = (129820218419502598999153/788347085009760000000000 : Rat) := by
  decide +kernel
theorem s_45_46 : terms 181 entries 45 46 = (7030258509938380097566660102257197/15797779340677216500280320000000000 : Rat) := by
  rw [terms_split 181 entries 45 23 23, s_45_23, s_68_23]
  decide +kernel
theorem s_0_91 : terms 181 entries 0 91 = (7703083407654229989958925193791799053710548910949/2236781132948783002967710784934943104000000000000 : Rat) := by
  rw [terms_split 181 entries 0 45 46, s_0_45, s_45_46]
  decide +kernel
theorem s_91_22 : terms 181 entries 91 22 = (1051877807636656834850901/10906593936757760000000000 : Rat) := by
  decide +kernel
theorem s_113_23 : terms 181 entries 113 23 = (29651470897195455248547/598886747360000000000000 : Rat) := by
  decide +kernel
theorem s_91_45 : terms 181 entries 91 45 = (4114952656849906382665701405539979/28193260391752211803520000000000000 : Rat) := by
  rw [terms_split 181 entries 91 22 23, s_91_22, s_113_23]
  decide +kernel
theorem s_136_23 : terms 181 entries 136 23 = (2037200536334679576726777/62337125389153280000000000 : Rat) := by
  decide +kernel
theorem s_159_23 : terms 181 entries 159 23 = (3098571195900522486123/381559570562560000000000 : Rat) := by
  decide +kernel
theorem s_136_46 : terms 181 entries 136 46 = (2094417694578182732832051704620221/51332283307988996546554880000000000 : Rat) := by
  rw [terms_split 181 entries 136 23 23, s_136_23, s_159_23]
  decide +kernel
theorem s_91_91 : terms 181 entries 91 91 = (72912632459836164910642264638294182359868989459299879/390415775478388666373263628854550775295520000000000000 : Rat) := by
  rw [terms_split 181 entries 91 45 46, s_91_45, s_136_46]
  decide +kernel
theorem s_0_182 : terms 181 entries 0 182 = (42107082485308986928530965300565040854169329851570244651677218042548380456970245380601/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [terms_split 181 entries 0 91 91, s_0_91, s_91_91]
  decide +kernel
theorem cesaro : cesLo 181 = (42107082485308986928530965300565040854169329851570244651677218042548380456970245380601/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat) := by
  rw [ces_terms_cap 181 700 (by decide), primes_eq, entries_eq]
  exact s_0_182
end FM06.Chunk0After10245Sum_181
namespace FM06.Lower.C0.Chunk0After10245.N181
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨181, (14107147/1048576 : Rat), (3526787/262144 : Rat), (53226771975237/10240000000000 : Rat), (324912741/62500000 : Rat), (0/1 : Rat), (0/1 : Rat), (42107082485308986928530965300565040854169329851570244651677218042548380456970245380601/11597888873188853253435934124353052927222462463476317138382558930993412480000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (763220028609/80000000000 : Rat)
theorem core_eq : coreData 181 = base := by
  unfold coreData; simp only [show 181<NP by decide,ite_true,FM06.Chunk0After10245Sum_181.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((542925141817+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,271678712785), (3,175118339339), (5,110258401943), (7,93798456829), (11,75355424314), (13,69483018187), (17,60994380135), (19,57789796704), (23,52680392402), (29,47095533774), (31,45603241156), (37,41876058587), (41,39856832790), (43,38954964983), (47,37325507505), (53,35231303613), (59,33464194716), (61,32930934680), (67,31482088571), (71,30616602978), (73,30210895227), (79,29084820855), (83,28402112976), (89,27464402752), (97,26349305965), (101,25839808535), (103,25599374482), (107,25130513816), (109,24907710210), (113,24478121568), (127,23129612050), (131,22783166817), (137,22292629816), (139,22137106624), (149,21398221135), (151,21258273625), (157,20858514624), (163,20476655092), (167,20236900975), (173,19885999743), (179,19555879797), (181,19450280247)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 13541 13797 542925141817 weights = [13560, 13566, 13572, 13590, 13596, 13620, 13650, 13662, 13680, 13692, 13710, 13728, 13734, 13740, 13770, 13776, 13794] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 13541≤q) (hi : q<13797) : sumDiv q (wList anchor) 0 ≤ 542925141817 ∨ Ankeny.Checker.checkGen q 181=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=542925141817) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13560.fallback
    · exact Q13566.fallback
    · exact Q13572.fallback
    · exact Q13590.fallback
    · exact Q13596.fallback
    · exact Q13620.fallback
    · exact Q13650.fallback
    · exact Q13662.fallback
    · exact Q13680.fallback
    · exact Q13692.fallback
    · exact Q13710.fallback
    · exact Q13728.fallback
    · exact Q13734.fallback
    · exact Q13740.fallback
    · exact Q13770.fallback
    · exact Q13776.fallback
    · exact Q13794.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 13797 13905 542925141817 weights = [13800, 13806, 13818, 13830, 13860, 13884, 13890] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 13797≤q) (hi : q<13905) : sumDiv q (wList anchor) 0 ≤ 542925141817 ∨ Ankeny.Checker.checkGen q 181=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=542925141817) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q13800.fallback
    · exact Q13806.fallback
    · exact Q13818.fallback
    · exact Q13830.fallback
    · exact Q13860.fallback
    · exact Q13884.fallback
    · exact Q13890.fallback
theorem family (q : Nat) (lo : 13541≤q) (hi : q<13905) : sumDiv q (wList anchor) 0 ≤ 542925141817 ∨ Ankeny.Checker.checkGen q 181=true := by
  by_cases bound0 : q < 13797
  · exact familyPart0 q (by omega) bound0
  · exact familyPart1 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨13541,13554,14054,14055⟩, ⟨13554,13567,14055,14057⟩, ⟨13567,13580,14057,14058⟩, ⟨13580,13593,14058,14060⟩, ⟨13593,13606,14060,14061⟩, ⟨13606,13619,14061,14062⟩, ⟨13619,13632,14062,14064⟩, ⟨13632,13645,14064,14065⟩, ⟨13645,13658,14065,14067⟩, ⟨13658,13671,14067,14068⟩, ⟨13671,13684,14068,14069⟩, ⟨13684,13697,14069,14071⟩, ⟨13697,13710,14071,14072⟩, ⟨13710,13723,14072,14074⟩, ⟨13723,13736,14074,14075⟩, ⟨13736,13749,14075,14076⟩, ⟨13749,13762,14076,14078⟩, ⟨13762,13775,14078,14079⟩, ⟨13775,13788,14079,14081⟩, ⟨13788,13801,14081,14082⟩, ⟨13801,13814,14082,14083⟩, ⟨13814,13827,14083,14085⟩, ⟨13827,13840,14085,14086⟩, ⟨13840,13853,14086,14088⟩, ⟨13853,13866,14088,14089⟩, ⟨13866,13879,14089,14090⟩, ⟨13879,13892,14090,14092⟩, ⟨13892,13905,14092,14093⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 13541 13905) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After10245.N181
