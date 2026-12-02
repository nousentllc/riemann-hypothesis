import FamilyRows
import Chunk0After49169Lift03
namespace FM06.Chunk0After49169Sum_242
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 242 entries 0 30 = (224789706847086787643239/82812073344000000000000 : Rat) := by
  decide +kernel
theorem s_30_30 : terms 242 entries 30 30 = (19321227275708058516546057/34900554997073920000000000 : Rat) := by
  decide +kernel
theorem s_0_60 : terms 242 entries 0 60 = (23958290424221046590678559506635237/7331035207396487338752000000000000 : Rat) := by
  rw [terms_split 242 entries 0 30 30, s_0_30, s_30_30]
  decide +kernel
theorem s_60_30 : terms 242 entries 60 30 = (5175447210524954995772574521/17231333432425263360000000000 : Rat) := by
  decide +kernel
theorem s_90_31 : terms 242 entries 90 31 = (49774543386342895192188471/329559909165279232000000000 : Rat) := by
  decide +kernel
theorem s_60_61 : terms 242 entries 60 61 = (7522837816160000887936065298885804081237/16666148222631917373772673464320000000000 : Rat) := by
  rw [terms_split 242 entries 60 30 31, s_60_30, s_90_31]
  decide +kernel
theorem s_0_121 : terms 242 entries 0 121 = (672411529741852437466524818495887114630624881140198624150051/180782610369026659009647477684402903791324167296000000000000 : Rat) := by
  rw [terms_split 242 entries 0 60 61, s_0_60, s_60_61]
  decide +kernel
theorem s_121_30 : terms 242 entries 121 30 = (712626163493097743427839559/7311256027313920000000000000 : Rat) := by
  decide +kernel
theorem s_151_31 : terms 242 entries 151 31 = (312406711679829150218209649277/4378086245834079201280000000000 : Rat) := by
  decide +kernel
theorem s_121_61 : terms 242 entries 121 61 = (2180730347104658416190446964673679445081169/12916979860599570650118632270720000000000000 : Rat) := by
  rw [terms_split 242 entries 121 30 31, s_121_30, s_151_31]
  decide +kernel
theorem s_182_30 : terms 242 entries 182 30 = (1834415414128370364194331/75562750290655232000000000 : Rat) := by
  decide +kernel
theorem s_212_31 : terms 242 entries 212 31 = (2277511865455821703145194149/385524861441287434240000000000 : Rat) := by
  decide +kernel
theorem s_182_61 : terms 242 entries 182 61 = (3548343107288887054815436151502021632901/117556006407894257310513839656960000000000 : Rat) := by
  rw [terms_split 242 entries 182 30 31, s_182_30, s_212_31]
  decide +kernel
theorem s_121_122 : terms 242 entries 121 122 = (487783811843802538095517901446270907459866667173843839305637443390487/2451040430112480949568853780449536786191105212345834114560000000000000 : Rat) := by
  rw [terms_split 242 entries 121 61 61, s_121_61, s_182_61]
  decide +kernel
theorem s_0_243 : terms 242 entries 0 243 = (94858537798947663912595571955933280628027146121244841978298113368862420117983723872702021141735975780402730791453/24208123201254160875235683894867531119442407120090895894259251098715069257842526046918214989004669440000000000000 : Rat) := by
  rw [terms_split 242 entries 0 121 122, s_0_121, s_121_122]
  decide +kernel
theorem cesaro : cesLo 242 = (94858537798947663912595571955933280628027146121244841978298113368862420117983723872702021141735975780402730791453/24208123201254160875235683894867531119442407120090895894259251098715069257842526046918214989004669440000000000000 : Rat) := by
  rw [ces_terms_cap 242 700 (by decide), primes_eq, entries_eq]
  exact s_0_243
end FM06.Chunk0After49169Sum_242
namespace FM06.Lower.C0.Chunk0After49169.N242
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨242, (8156007/524288 : Rat), (16312015/1048576 : Rat), (14050093344681/2560000000000 : Rat), (878239138923/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (94858537798947663912595571955933280628027146121244841978298113368862420117983723872702021141735975780402730791453/24208123201254160875235683894867531119442407120090895894259251098715069257842526046918214989004669440000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (881921483321/80000000000 : Rat)
theorem core_eq : coreData 242 = base := by
  unfold coreData; simp only [show 242<NP by decide,ite_true,FM06.Chunk0After49169Sum_242.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((687161289883+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,302813707815), (3,196424697778), (5,123325318026), (7,105218923826), (11,84938506976), (13,78482675071), (17,69151628325), (19,65629205065), (23,60013243747), (29,53874045461), (31,52233518640), (37,48135336061), (41,45914683535), (43,44922660173), (47,43130064058), (53,40825637692), (59,38880401971), (61,38293290873), (67,36697599477), (71,35744119428), (73,35297066510), (79,34055927531), (83,33303200518), (89,32268967837), (97,31038509649), (101,30476078080), (103,30210588921), (107,29692811815), (109,29446700594), (113,28972083732), (127,27481344073), (131,27098118111), (137,26555316654), (139,26383175415), (149,25565018915), (151,25409993329), (157,24967047782), (163,24543763645), (167,24277917272), (173,23888689840), (179,23522375648), (181,23405170158), (191,22836797940), (193,22729911111), (197,22519195061), (199,22415310779), (211,21821503077), (223,21274303327), (227,21102302511), (229,21017306983), (233,20852714632), (239,20608706059), (241,20530852409)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 59950 60206 687161289883 weights = [60030, 60060, 60180] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 59950≤q) (hi : q<60206) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q60030.fallback
    · exact Q60060.fallback
    · exact Q60180.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 60206 60462 687161289883 weights = [60270, 60390, 60420, 60450] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 60206≤q) (hi : q<60462) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q60270.fallback
    · exact Q60390.fallback
    · exact Q60420.fallback
    · exact Q60450.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 60462 60718 687161289883 weights = [60480, 60522, 60606, 60630, 60690] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 60462≤q) (hi : q<60718) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q60480.fallback
    · exact Q60522.fallback
    · exact Q60606.fallback
    · exact Q60630.fallback
    · exact Q60690.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 60718 60974 687161289883 weights = [60720, 60762, 60840, 60900, 60918] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 60718≤q) (hi : q<60974) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q60720.fallback
    · exact Q60762.fallback
    · exact Q60840.fallback
    · exact Q60900.fallback
    · exact Q60918.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 60974 61230 687161289883 weights = [60984, 60990, 60996, 61050, 61110, 61194, 61200] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 60974≤q) (hi : q<61230) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q60984.fallback
    · exact Q60990.fallback
    · exact Q60996.fallback
    · exact Q61050.fallback
    · exact Q61110.fallback
    · exact Q61194.fallback
    · exact Q61200.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 61230 61298 687161289883 weights = [61230] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 61230≤q) (hi : q<61298) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=687161289883) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl
    · exact Q61230.fallback
theorem family (q : Nat) (lo : 59950≤q) (hi : q<61298) : sumDiv q (wList anchor) 0 ≤ 687161289883 ∨ Ankeny.Checker.checkGen q 242=true := by
  by_cases bound0 : q < 60206
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 60462
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 60718
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 60974
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 61230
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨59950,60008,16252,16253⟩, ⟨60008,60066,16253,16255⟩, ⟨60066,60124,16255,16256⟩, ⟨60124,60182,16256,16258⟩, ⟨60182,60240,16258,16259⟩, ⟨60240,60298,16259,16260⟩, ⟨60298,60356,16260,16262⟩, ⟨60356,60414,16262,16263⟩, ⟨60414,60472,16263,16265⟩, ⟨60472,60531,16265,16266⟩, ⟨60531,60590,16266,16268⟩, ⟨60590,60649,16268,16269⟩, ⟨60649,60708,16269,16270⟩, ⟨60708,60767,16270,16272⟩, ⟨60767,60826,16272,16273⟩, ⟨60826,60885,16273,16275⟩, ⟨60885,60944,16275,16276⟩, ⟨60944,61003,16276,16278⟩, ⟨61003,61062,16278,16279⟩, ⟨61062,61121,16279,16280⟩, ⟨61121,61180,16280,16282⟩, ⟨61180,61239,16282,16283⟩, ⟨61239,61298,16283,16285⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 59950 61298) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N242
namespace FM06.Chunk0After49169Sum_243
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 243 entries 0 30 = (551854972220547049867123/203265998208000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 243 entries 30 31 = (14240146390993577902575347/25699499588754432000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 243 entries 0 61 = (14706078974477957311026909401056871/4498589786356935412416000000000000 : Rat) := by
  rw [terms_split 243 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_30 : terms 243 entries 61 30 = (1542586659118659255299982971/5126677715432309760000000000 : Rat) := by
  decide +kernel
theorem s_91_31 : terms 243 entries 91 31 = (979538336815642560502431241/6066898327815367680000000000 : Rat) := by
  decide +kernel
theorem s_61_61 : terms 243 entries 61 61 = (17337593780721536455367461971600055676501/37498833500921814090988515294720000000000 : Rat) := by
  rw [terms_split 243 entries 61 30 31, s_61_30, s_91_31]
  decide +kernel
theorem s_0_122 : terms 243 entries 0 122 = (252964059774191169239862691563827930814155136719809071112591/67793478888384997128617804131651088921746562736000000000000 : Rat) := by
  rw [terms_split 243 entries 0 61 61, s_0_61, s_61_61]
  decide +kernel
theorem s_122_30 : terms 243 entries 122 30 = (37173392278487138988958377187/369520547397010560000000000000 : Rat) := by
  decide +kernel
theorem s_152_31 : terms 243 entries 152 31 = (144186189583299188474155813/2426146529422037760000000000 : Rat) := by
  decide +kernel
theorem s_122_61 : terms 243 entries 122 61 = (1383756330682922520238945537346463618929609/8646903873624505972393464577920000000000000 : Rat) := by
  rw [terms_split 243 entries 122 30 31, s_122_30, s_152_31]
  decide +kernel
theorem s_183_30 : terms 243 entries 183 30 = (1563426297184327404205331/63229160883709440000000000 : Rat) := by
  decide +kernel
theorem s_213_31 : terms 243 entries 213 31 = (139001585563017552131443619/21506552187840414720000000000 : Rat) := by
  decide +kernel
theorem s_183_61 : terms 243 entries 183 61 = (613612020672621168610513788192727633289/19673629171569080252379382256640000000000 : Rat) := by
  rw [terms_split 243 entries 183 30 31, s_183_30, s_213_31]
  decide +kernel
theorem s_122_122 : terms 243 entries 122 122 = (1089401452657602440842445035477857827763061820102418163828346736289/5697149760075498074927604345053158852200399512167486320000000000000 : Rat) := by
  rw [terms_split 243 entries 122 61 61, s_122_61, s_183_61]
  decide +kernel
theorem s_0_244 : terms 243 entries 0 244 = (202327516938031021977158225550560628509683154748174681576055438540729593056327075658940902653335108067151142973/51579807957217672319394212844177978237448310625193670229245563420557675975516745838604151254981540000000000000 : Rat) := by
  rw [terms_split 243 entries 0 122 122, s_0_122, s_122_122]
  decide +kernel
theorem cesaro : cesLo 243 = (202327516938031021977158225550560628509683154748174681576055438540729593056327075658940902653335108067151142973/51579807957217672319394212844177978237448310625193670229245563420557675975516745838604151254981540000000000000 : Rat) := by
  rw [ces_terms_cap 243 700 (by decide), primes_eq, entries_eq]
  exact s_0_244
end FM06.Chunk0After49169Sum_243
namespace FM06.Lower.C0.Chunk0After49169.N243
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨243, (8172841/524288 : Rat), (16345683/1048576 : Rat), (11249778736269/2048000000000 : Rat), (219749317163/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (202327516938031021977158225550560628509683154748174681576055438540729593056327075658940902653335108067151142973/51579807957217672319394212844177978237448310625193670229245563420557675975516745838604151254981540000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1767417006793/160000000000 : Rat)
theorem core_eq : coreData 243 = base := by
  unfold coreData; simp only [show 243<NP by decide,ite_true,FM06.Chunk0After49169Sum_243.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((689486659145+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,303311611077), (3,196770055235), (5,123535218341), (7,105403184280), (11,85094113356), (13,78629170345), (17,69284953900), (19,65757556475), (23,60133659800), (29,53985765998), (31,52342911220), (37,48238897478), (41,46015075337), (43,45021632595), (47,43226466518), (53,40918725158), (59,38970677974), (61,38382716115), (67,36784704200), (71,35829832431), (73,35382125384), (79,34139164907), (83,33385328827), (89,32349566427), (97,31117278551), (101,30554006800), (103,30288120105), (107,29769566027), (109,29523084653), (113,29047752387), (127,27554750978), (131,27170939672), (137,26627306228), (139,26454900446), (149,25635481005), (151,25480215049), (157,25036581139), (163,24612636244), (167,24346373777), (173,23956534581), (179,23589642676), (181,23472251950), (191,22902977244), (193,22795920196), (197,22584867803), (199,22480817315), (211,21886055443), (223,21337969995), (227,21165689566), (229,21080555555), (233,20915694825), (239,20671286707), (241,20593305464)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 61298 61554 689486659145 weights = [61320, 61380, 61404, 61410, 61446, 61530] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 61298≤q) (hi : q<61554) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q61320.fallback
    · exact Q61380.fallback
    · exact Q61404.fallback
    · exact Q61410.fallback
    · exact Q61446.fallback
    · exact Q61530.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 61554 61810 689486659145 weights = [61620, 61698, 61710, 61740, 61770] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 61554≤q) (hi : q<61810) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q61620.fallback
    · exact Q61698.fallback
    · exact Q61710.fallback
    · exact Q61740.fallback
    · exact Q61770.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 61810 62066 689486659145 weights = [61908, 61950, 62010, 62040] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 61810≤q) (hi : q<62066) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q61908.fallback
    · exact Q61950.fallback
    · exact Q62010.fallback
    · exact Q62040.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 62066 62322 689486659145 weights = [62118, 62130, 62160, 62220, 62238, 62244, 62310] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 62066≤q) (hi : q<62322) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q62118.fallback
    · exact Q62130.fallback
    · exact Q62160.fallback
    · exact Q62220.fallback
    · exact Q62238.fallback
    · exact Q62244.fallback
    · exact Q62310.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 62322 62578 689486659145 weights = [62322, 62370, 62400] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 62322≤q) (hi : q<62578) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q62322.fallback
    · exact Q62370.fallback
    · exact Q62400.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 62578 62678 689486659145 weights = [62580, 62634] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 62578≤q) (hi : q<62678) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=689486659145) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl
    · exact Q62580.fallback
    · exact Q62634.fallback
theorem family (q : Nat) (lo : 61298≤q) (hi : q<62678) : sumDiv q (wList anchor) 0 ≤ 689486659145 ∨ Ankeny.Checker.checkGen q 243=true := by
  by_cases bound0 : q < 61554
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 61810
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 62066
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 62322
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 62578
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨61298,61357,16285,16286⟩, ⟨61357,61416,16286,16288⟩, ⟨61416,61475,16288,16289⟩, ⟨61475,61535,16289,16290⟩, ⟨61535,61595,16290,16292⟩, ⟨61595,61655,16292,16293⟩, ⟨61655,61715,16293,16295⟩, ⟨61715,61775,16295,16296⟩, ⟨61775,61835,16296,16298⟩, ⟨61835,61895,16298,16299⟩, ⟨61895,61955,16299,16300⟩, ⟨61955,62015,16300,16302⟩, ⟨62015,62075,16302,16303⟩, ⟨62075,62135,16303,16305⟩, ⟨62135,62195,16305,16306⟩, ⟨62195,62255,16306,16308⟩, ⟨62255,62315,16308,16309⟩, ⟨62315,62375,16309,16310⟩, ⟨62375,62435,16310,16312⟩, ⟨62435,62495,16312,16313⟩, ⟨62495,62556,16313,16315⟩, ⟨62556,62617,16315,16316⟩, ⟨62617,62678,16316,16318⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 61298 62678) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N243
namespace FM06.Chunk0After49169Sum_244
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_30 : terms 244 entries 0 30 = (1247003987333484392364239/459230588544000000000000 : Rat) := by
  decide +kernel
theorem s_30_31 : terms 244 entries 30 31 = (214670891697018693395253783/387078882694819840000000000 : Rat) := by
  decide +kernel
theorem s_0_61 : terms 244 entries 0 61 = (265877648414774950699504583865059749/81307845027488314120704000000000000 : Rat) := by
  rw [terms_split 244 entries 0 30 31, s_0_30, s_30_31]
  decide +kernel
theorem s_61_30 : terms 244 entries 61 30 = (343410671378753769016544953/1139261714540513280000000000 : Rat) := by
  decide +kernel
theorem s_91_31 : terms 244 entries 91 31 = (1480025523850252395660599847/9137797481400924160000000000 : Rat) := by
  decide +kernel
theorem s_61_61 : terms 244 entries 61 61 = (3861547118241176114553280698245535070163/8333074111315958686886336732160000000000 : Rat) := by
  rw [terms_split 244 entries 61 30 31, s_61_30, s_91_31]
  decide +kernel
theorem s_0_122 : terms 244 entries 0 122 = (2699744090931336796180002926668788639659422234505324853379829/723130441476106636038589910737611615165296669184000000000000 : Rat) := by
  rw [terms_split 244 entries 0 61 61, s_0_61, s_61_61]
  decide +kernel
theorem s_122_30 : terms 244 entries 122 30 = (28144475623801162949961027897/278280906064415360000000000000 : Rat) := by
  decide +kernel
theorem s_152_31 : terms 244 entries 152 31 = (1753807407633916825660695351/29233568058221096960000000000 : Rat) := by
  decide +kernel
theorem s_122_61 : terms 244 entries 122 61 = (4197024071689887890193897763987404150542691/26047463520547894534123522926080000000000000 : Rat) := by
  rw [terms_split 244 entries 122 30 31, s_122_30, s_152_31]
  decide +kernel
theorem s_183_31 : terms 244 entries 183 31 = (9589038495570077029492317/380936179151237120000000000 : Rat) := by
  decide +kernel
theorem s_214_31 : terms 244 entries 214 31 = (1153299757767714337487234587/163987460432283162240000000000 : Rat) := by
  decide +kernel
theorem s_183_62 : terms 244 entries 183 62 = (51532163781148014111790615635421234714313/1600121839287618527193523090206720000000000 : Rat) := by
  rw [terms_split 244 entries 183 31 31, s_183_31, s_214_31]
  decide +kernel
theorem s_122_123 : terms 244 entries 122 123 = (403133806740241653333352972110130411996866647592722144343636951876899/2085156812187632295423503190289456139905346221453299993120000000000000 : Rat) := by
  rw [terms_split 244 entries 122 61 62, s_122_61, s_183_62]
  decide +kernel
theorem s_0_245 : terms 244 entries 0 245 = (25925231671267680421923245316776966259002619962643622610725663709799702727832631595726218360505836888960388627669/6602215418523862056882459244054781214393383760024789789343432117831382524866143467341331360637637120000000000000 : Rat) := by
  rw [terms_split 244 entries 0 122 123, s_0_122, s_122_123]
  decide +kernel
theorem cesaro : cesLo 244 = (25925231671267680421923245316776966259002619962643622610725663709799702727832631595726218360505836888960388627669/6602215418523862056882459244054781214393383760024789789343432117831382524866143467341331360637637120000000000000 : Rat) := by
  rw [ces_terms_cap 244 700 (by decide), primes_eq, entries_eq]
  exact s_0_245
end FM06.Chunk0After49169Sum_244
namespace FM06.Lower.C0.Chunk0After49169.N244
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨244, (1023705/65536 : Rat), (16379281/1048576 : Rat), (56290482512163/10240000000000 : Rat), (439823547067/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (25925231671267680421923245316776966259002619962643622610725663709799702727832631595726218360505836888960388627669/6602215418523862056882459244054781214393383760024789789343432117831382524866143467341331360637637120000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (55343470217/5000000000 : Rat)
theorem core_eq : coreData 244 = base := by
  unfold coreData; simp only [show 244<NP by decide,ite_true,FM06.Chunk0After49169Sum_244.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((691830357980+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,303776795056), (3,197086332755), (5,123730036324), (7,105573148856), (11,85236403155), (13,78762691275), (17,69405834574), (19,65873675824), (23,60242202392), (29,54086034466), (31,52440971180), (37,48331437088), (41,46104623312), (43,45109842615), (47,43312257801), (53,41001404559), (59,39050724449), (61,38461967806), (67,36861789500), (71,35905621332), (73,35457305477), (79,34212652223), (83,33457787020), (89,32420607232), (97,31186627416), (101,30622580236), (103,30356326296), (107,29837056478), (109,29590233984), (113,29114243154), (127,27619164548), (131,27234816756), (137,26690421320), (139,26517773262), (149,25697199640), (151,25541714367), (157,25097452138), (163,24672905271), (167,24406263490), (173,24015867985), (179,23648450688), (181,23530891474), (191,22960797704), (193,22853586091), (197,22642228611), (199,22538027517), (211,21942401832), (223,21393515667), (227,21220982554), (229,21135723507), (233,20970620286), (239,20725851859), (241,20647755432)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq0 : FM06.Chunk0.CRT.budgetMisses 62678 62934 691830357980 weights = [62700, 62730, 62790, 62832] := by decide +kernel
theorem familyPart0 (q : Nat) (lo : 62678≤q) (hi : q<62934) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq0] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q62700.fallback
    · exact Q62730.fallback
    · exact Q62790.fallback
    · exact Q62832.fallback
theorem candidates_eq1 : FM06.Chunk0.CRT.budgetMisses 62934 63190 691830357980 weights = [63000, 63030, 63042, 63180] := by decide +kernel
theorem familyPart1 (q : Nat) (lo : 62934≤q) (hi : q<63190) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq1] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl
    · exact Q63000.fallback
    · exact Q63030.fallback
    · exact Q63042.fallback
    · exact Q63180.fallback
theorem candidates_eq2 : FM06.Chunk0.CRT.budgetMisses 63190 63446 691830357980 weights = [63210, 63240, 63270, 63294, 63336, 63360, 63420] := by decide +kernel
theorem familyPart2 (q : Nat) (lo : 63190≤q) (hi : q<63446) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq2] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q63210.fallback
    · exact Q63240.fallback
    · exact Q63270.fallback
    · exact Q63294.fallback
    · exact Q63336.fallback
    · exact Q63360.fallback
    · exact Q63420.fallback
theorem candidates_eq3 : FM06.Chunk0.CRT.budgetMisses 63446 63702 691830357980 weights = [63492, 63510, 63546, 63570, 63630, 63690] := by decide +kernel
theorem familyPart3 (q : Nat) (lo : 63446≤q) (hi : q<63702) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq3] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q63492.fallback
    · exact Q63510.fallback
    · exact Q63546.fallback
    · exact Q63570.fallback
    · exact Q63630.fallback
    · exact Q63690.fallback
theorem candidates_eq4 : FM06.Chunk0.CRT.budgetMisses 63702 63958 691830357980 weights = [63714, 63750, 63756, 63840, 63954] := by decide +kernel
theorem familyPart4 (q : Nat) (lo : 63702≤q) (hi : q<63958) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq4] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl
    · exact Q63714.fallback
    · exact Q63750.fallback
    · exact Q63756.fallback
    · exact Q63840.fallback
    · exact Q63954.fallback
theorem candidates_eq5 : FM06.Chunk0.CRT.budgetMisses 63958 64090 691830357980 weights = [63960, 64020, 64050] := by decide +kernel
theorem familyPart5 (q : Nat) (lo : 63958≤q) (hi : q<64090) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=691830357980) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq5] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl
    · exact Q63960.fallback
    · exact Q64020.fallback
    · exact Q64050.fallback
theorem family (q : Nat) (lo : 62678≤q) (hi : q<64090) : sumDiv q (wList anchor) 0 ≤ 691830357980 ∨ Ankeny.Checker.checkGen q 244=true := by
  by_cases bound0 : q < 62934
  · exact familyPart0 q (by omega) bound0
  · by_cases bound1 : q < 63190
    · exact familyPart1 q (by omega) bound1
    · by_cases bound2 : q < 63446
      · exact familyPart2 q (by omega) bound2
      · by_cases bound3 : q < 63702
        · exact familyPart3 q (by omega) bound3
        · by_cases bound4 : q < 63958
          · exact familyPart4 q (by omega) bound4
          · exact familyPart5 q (by omega) hi
def rowData : List FM06.LowerRows.Row := [⟨62678,62739,16318,16319⟩, ⟨62739,62800,16319,16321⟩, ⟨62800,62861,16321,16322⟩, ⟨62861,62922,16322,16323⟩, ⟨62922,62983,16323,16325⟩, ⟨62983,63044,16325,16326⟩, ⟨63044,63105,16326,16328⟩, ⟨63105,63166,16328,16329⟩, ⟨63166,63227,16329,16331⟩, ⟨63227,63288,16331,16332⟩, ⟨63288,63349,16332,16333⟩, ⟨63349,63410,16333,16335⟩, ⟨63410,63471,16335,16336⟩, ⟨63471,63532,16336,16338⟩, ⟨63532,63594,16338,16339⟩, ⟨63594,63656,16339,16341⟩, ⟨63656,63718,16341,16342⟩, ⟨63718,63780,16342,16343⟩, ⟨63780,63842,16343,16345⟩, ⟨63842,63904,16345,16346⟩, ⟨63904,63966,16346,16348⟩, ⟨63966,64028,16348,16349⟩, ⟨64028,64090,16349,16351⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 62678 64090) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0After49169.N244
