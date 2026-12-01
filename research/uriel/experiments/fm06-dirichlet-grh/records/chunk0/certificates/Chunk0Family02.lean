import FamilyRows
import Chunk0Lift02
namespace FM06.LowerSum0_102
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_25 : terms 102 entries 0 25 = (82772936599477676959/34613196800000000000 : Rat) := by
  decide +kernel
theorem s_25_26 : terms 102 entries 25 26 = (9103384524067368590976593/18758147818368000000000000 : Rat) := by
  decide +kernel
theorem s_0_51 : terms 102 entries 0 51 = (613105376894374715124210224621/213130075512297216000000000000 : Rat) := by
  rw [terms_split 102 entries 0 25 26, s_0_25, s_25_26]
  decide +kernel
theorem s_51_26 : terms 102 entries 51 26 = (3522112283942255291687561/23061768139550720000000000 : Rat) := by
  decide +kernel
theorem s_77_26 : terms 102 entries 77 26 = (615701414001478962112213/17914705842032640000000000 : Rat) := by
  decide +kernel
theorem s_51_52 : terms 102 entries 51 52 = (11100753785950551545214205350750817/59332604609548984798854144000000000 : Rat) := by
  rw [terms_split 102 entries 51 26 26, s_51_26, s_77_26]
  decide +kernel
theorem s_0_103 : terms 102 entries 0 103 = (43638988839822917925868348762280097980982791086003/14243578004224391992248724445893817088000000000000 : Rat) := by
  rw [terms_split 102 entries 0 51 52, s_0_51, s_51_52]
  decide +kernel
theorem cesaro : cesLo 102 = (43638988839822917925868348762280097980982791086003/14243578004224391992248724445893817088000000000000 : Rat) := by
  rw [ces_terms_cap 102 700 (by decide), primes_eq, entries_eq]
  exact s_0_103
end FM06.LowerSum0_102
namespace FM06.Lower.C0.N102
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨102, (5295049/524288 : Rat), (10590099/1048576 : Rat), (2959738459881/640000000000 : Rat), (740042919751/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (43638988839822917925868348762280097980982791086003/14243578004224391992248724445893817088000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1148349930941/160000000000 : Rat)
theorem core_eq : coreData 102 = base := by
  unfold coreData; simp only [show 102<NP by decide,ite_true,FM06.LowerSum0_102.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((339421125832+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,219980948394), (3,139265139466), (5,88461924276), (7,74682520099), (11,59249876009), (13,54339205084), (17,47245809880), (19,44570094032), (23,40307194736), (29,35654102227), (31,34412234472), (37,31314029474), (41,29638018655), (43,28890098205), (47,27539938080), (53,25807180037), (59,24347535503), (61,23907601860), (67,22713522892), (71,22001255836), (73,21667638671), (79,20742679297), (83,20182656015), (89,19414465149), (97,18502626759), (101,18086684476)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1264 1309 339421125832 weights = [1266, 1272, 1274, 1278, 1284, 1290, 1296, 1300, 1302, 1308] := by decide +kernel
theorem family (q : Nat) (lo : 1264≤q) (hi : q<1309) :
    sumDiv q (wList anchor) 0 ≤ 339421125832 ∨ Ankeny.Checker.checkGen q 102=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=339421125832) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1266.fallback
    · exact Q1272.fallback
    · exact Q1274.fallback
    · exact Q1278.fallback
    · exact Q1284.fallback
    · exact Q1290.fallback
    · exact Q1296.fallback
    · exact Q1300.fallback
    · exact Q1302.fallback
    · exact Q1308.fallback
def rowData : List FM06.LowerRows.Row := [⟨1264,1265,10551,10552⟩, ⟨1265,1266,10552,10553⟩, ⟨1266,1267,10553,10554⟩, ⟨1267,1268,10554,10555⟩, ⟨1268,1269,10555,10556⟩, ⟨1269,1270,10556,10558⟩, ⟨1270,1271,10558,10559⟩, ⟨1271,1272,10559,10560⟩, ⟨1272,1273,10560,10561⟩, ⟨1273,1274,10561,10562⟩, ⟨1274,1275,10562,10563⟩, ⟨1275,1276,10563,10565⟩, ⟨1276,1277,10565,10566⟩, ⟨1277,1278,10566,10567⟩, ⟨1278,1279,10567,10568⟩, ⟨1279,1280,10568,10569⟩, ⟨1280,1281,10569,10570⟩, ⟨1281,1282,10570,10571⟩, ⟨1282,1283,10571,10573⟩, ⟨1283,1284,10573,10574⟩, ⟨1284,1285,10574,10575⟩, ⟨1285,1286,10575,10576⟩, ⟨1286,1287,10576,10577⟩, ⟨1287,1288,10577,10578⟩, ⟨1288,1289,10578,10580⟩, ⟨1289,1290,10580,10581⟩, ⟨1290,1291,10581,10582⟩, ⟨1291,1292,10582,10583⟩, ⟨1292,1293,10583,10584⟩, ⟨1293,1294,10584,10585⟩, ⟨1294,1295,10585,10586⟩, ⟨1295,1296,10586,10588⟩, ⟨1296,1297,10588,10589⟩, ⟨1297,1298,10589,10590⟩, ⟨1298,1299,10590,10591⟩, ⟨1299,1300,10591,10592⟩, ⟨1300,1301,10592,10593⟩, ⟨1301,1302,10593,10594⟩, ⟨1302,1303,10594,10595⟩, ⟨1303,1304,10595,10597⟩, ⟨1304,1305,10597,10598⟩, ⟨1305,1306,10598,10599⟩, ⟨1306,1307,10599,10600⟩, ⟨1307,1308,10600,10601⟩, ⟨1308,1309,10601,10602⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1264 1309) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N102
namespace FM06.LowerSum0_103
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 103 entries 0 26 = (21767434555544819287981/8912898176000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 103 entries 26 26 = (199638087933298156101181/454609229480448000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 103 entries 0 52 = (31626621556603050001013534046319/10976198888883306624000000000000 : Rat) := by
  rw [terms_split 103 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 103 entries 52 26 = (271005437122408580063721/1746589792921856000000000 : Rat) := by
  decide +kernel
theorem s_78_26 : terms 103 entries 78 26 = (496735771524938337422581/13567755159774720000000000 : Rat) := by
  decide +kernel
theorem s_52_52 : terms 103 entries 52 52 = (172350161034935637283051905434988917/898714452174050799159114240000000000 : Rat) := by
  rw [terms_split 103 entries 52 26 26, s_52_26, s_78_26]
  decide +kernel
theorem s_0_104 : terms 103 entries 0 104 = (38323032352863389120406729287758366218435305757139789/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [terms_split 103 entries 0 52 52, s_0_52, s_52_52]
  decide +kernel
theorem cesaro : cesLo 103 = (38323032352863389120406729287758366218435305757139789/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [ces_terms_cap 103 700 (by decide), primes_eq, entries_eq]
  exact s_0_104
end FM06.LowerSum0_103
namespace FM06.Lower.C0.N103
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨103, (2660471/262144 : Rat), (10641885/1048576 : Rat), (23726427981669/5120000000000 : Rat), (741559179209/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (38323032352863389120406729287758366218435305757139789/12470252542698455189213758252380036860544000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (230796350357/32000000000 : Rat)
theorem core_eq : coreData 103 = base := by
  unfold coreData; simp only [show 103<NP by decide,ite_true,FM06.LowerSum0_103.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((342119518335+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,220749980872), (3,139801025632), (5,88786826093), (7,74967751196), (11,59490367548), (13,54565346314), (17,47451068110), (19,44767412860), (23,40491770814), (29,35824600101), (31,34578936562), (37,31471176864), (41,29789935989), (43,29039666519), (47,27685237885), (53,25946941417), (59,24482574390), (61,24041203822), (67,22843199694), (71,22128566898), (73,21793835719), (79,20865764051), (83,20303839427), (89,19533017748), (97,18618018975), (101,18200619406), (103,18003712385)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1309 1356 342119518335 weights = [1314, 1320, 1326, 1330, 1332, 1338, 1344, 1350] := by decide +kernel
theorem family (q : Nat) (lo : 1309≤q) (hi : q<1356) :
    sumDiv q (wList anchor) 0 ≤ 342119518335 ∨ Ankeny.Checker.checkGen q 103=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=342119518335) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1314.fallback
    · exact Q1320.fallback
    · exact Q1326.fallback
    · exact Q1330.fallback
    · exact Q1332.fallback
    · exact Q1338.fallback
    · exact Q1344.fallback
    · exact Q1350.fallback
def rowData : List FM06.LowerRows.Row := [⟨1309,1310,10602,10603⟩, ⟨1310,1311,10603,10605⟩, ⟨1311,1312,10605,10606⟩, ⟨1312,1313,10606,10607⟩, ⟨1313,1314,10607,10608⟩, ⟨1314,1315,10608,10609⟩, ⟨1315,1316,10609,10610⟩, ⟨1316,1317,10610,10611⟩, ⟨1317,1318,10611,10612⟩, ⟨1318,1319,10612,10613⟩, ⟨1319,1320,10613,10615⟩, ⟨1320,1321,10615,10616⟩, ⟨1321,1322,10616,10617⟩, ⟨1322,1323,10617,10618⟩, ⟨1323,1324,10618,10619⟩, ⟨1324,1325,10619,10620⟩, ⟨1325,1326,10620,10621⟩, ⟨1326,1327,10621,10622⟩, ⟨1327,1328,10622,10624⟩, ⟨1328,1329,10624,10625⟩, ⟨1329,1330,10625,10626⟩, ⟨1330,1331,10626,10627⟩, ⟨1331,1332,10627,10628⟩, ⟨1332,1333,10628,10629⟩, ⟨1333,1334,10629,10630⟩, ⟨1334,1335,10630,10631⟩, ⟨1335,1336,10631,10632⟩, ⟨1336,1337,10632,10634⟩, ⟨1337,1338,10634,10635⟩, ⟨1338,1339,10635,10636⟩, ⟨1339,1340,10636,10637⟩, ⟨1340,1341,10637,10638⟩, ⟨1341,1342,10638,10639⟩, ⟨1342,1343,10639,10640⟩, ⟨1343,1344,10640,10641⟩, ⟨1344,1345,10641,10642⟩, ⟨1345,1346,10642,10643⟩, ⟨1346,1347,10643,10645⟩, ⟨1347,1348,10645,10646⟩, ⟨1348,1349,10646,10647⟩, ⟨1349,1350,10647,10648⟩, ⟨1350,1351,10648,10649⟩, ⟨1351,1352,10649,10650⟩, ⟨1352,1353,10650,10651⟩, ⟨1353,1354,10651,10652⟩, ⟨1354,1355,10652,10653⟩, ⟨1355,1356,10653,10654⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1309 1356) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N103
namespace FM06.LowerSum0_104
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 104 entries 0 26 = (3384452052331781482357/1384527872000000000000 : Rat) := by
  decide +kernel
theorem s_26_26 : terms 104 entries 26 26 = (4053357005080334794778293/9180458226401280000000000 : Rat) := by
  decide +kernel
theorem s_0_52 : terms 104 entries 0 52 = (2460374530122537656207103587459/852520302049188864000000000000 : Rat) := by
  rw [terms_split 104 entries 0 26 26, s_0_26, s_26_26]
  decide +kernel
theorem s_52_26 : terms 104 entries 52 26 = (11114098117965920530034997/70541879015096320000000000 : Rat) := by
  decide +kernel
theorem s_78_27 : terms 104 entries 78 27 = (221500243646798143947919529/5644186146466283520000000000 : Rat) := by
  decide +kernel
theorem s_52_53 : terms 104 entries 52 53 = (36787805183780158463134664729302224341/186932606052202566225095761920000000000 : Rat) := by
  rw [terms_split 104 entries 52 26 27, s_52_26, s_78_27]
  decide +kernel
theorem s_0_105 : terms 104 entries 0 105 = (153773091185669666558941013850293622332140967435226331/49881010170793820756855033009520147442176000000000000 : Rat) := by
  rw [terms_split 104 entries 0 52 53, s_0_52, s_52_53]
  decide +kernel
theorem cesaro : cesLo 104 = (153773091185669666558941013850293622332140967435226331/49881010170793820756855033009520147442176000000000000 : Rat) := by
  rw [ces_terms_cap 104 700 (by decide), primes_eq, entries_eq]
  exact s_0_105
end FM06.LowerSum0_104
namespace FM06.Lower.C0.N104
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨104, (5346709/524288 : Rat), (10693419/1048576 : Rat), (47556828040383/10240000000000 : Rat), (371591871457/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (153773091185669666558941013850293622332140967435226331/49881010170793820756855033009520147442176000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (579752634191/80000000000 : Rat)
theorem core_eq : coreData 104 = base := by
  unfold coreData; simp only [show 104<NP by decide,ite_true,FM06.LowerSum0_104.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((344882394543+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,221546197652), (3,140361256197), (5,89124189667), (7,75264778101), (11,59741806063), (13,54802132473), (17,47666498464), (19,44974711827), (23,40686000899), (29,36004364977), (31,34754795133), (37,31637191801), (41,29950554403), (43,29197859571), (47,27839020248), (53,26094993574), (59,24625734865), (61,24182874142), (67,22980798156), (71,22263708633), (73,21927820136), (79,20996512964), (83,20432610340), (89,19659049968), (97,18740758242), (101,18321838950), (103,18124214627)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1356 1403 344882394543 weights = [1356, 1360, 1362, 1365, 1368, 1374, 1380, 1386, 1392, 1398, 1400] := by decide +kernel
theorem family (q : Nat) (lo : 1356≤q) (hi : q<1403) :
    sumDiv q (wList anchor) 0 ≤ 344882394543 ∨ Ankeny.Checker.checkGen q 104=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=344882394543) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1356.fallback
    · exact Q1360.fallback
    · exact Q1362.fallback
    · exact Q1365.fallback
    · exact Q1368.fallback
    · exact Q1374.fallback
    · exact Q1380.fallback
    · exact Q1386.fallback
    · exact Q1392.fallback
    · exact Q1398.fallback
    · exact Q1400.fallback
def rowData : List FM06.LowerRows.Row := [⟨1356,1357,10654,10655⟩, ⟨1357,1358,10655,10657⟩, ⟨1358,1359,10657,10658⟩, ⟨1359,1360,10658,10659⟩, ⟨1360,1361,10659,10660⟩, ⟨1361,1362,10660,10661⟩, ⟨1362,1363,10661,10662⟩, ⟨1363,1364,10662,10663⟩, ⟨1364,1365,10663,10664⟩, ⟨1365,1366,10664,10665⟩, ⟨1366,1367,10665,10666⟩, ⟨1367,1368,10666,10667⟩, ⟨1368,1369,10667,10668⟩, ⟨1369,1370,10668,10670⟩, ⟨1370,1371,10670,10671⟩, ⟨1371,1372,10671,10672⟩, ⟨1372,1373,10672,10673⟩, ⟨1373,1374,10673,10674⟩, ⟨1374,1375,10674,10675⟩, ⟨1375,1376,10675,10676⟩, ⟨1376,1377,10676,10677⟩, ⟨1377,1378,10677,10678⟩, ⟨1378,1379,10678,10679⟩, ⟨1379,1380,10679,10680⟩, ⟨1380,1381,10680,10681⟩, ⟨1381,1382,10681,10682⟩, ⟨1382,1383,10682,10683⟩, ⟨1383,1384,10683,10685⟩, ⟨1384,1385,10685,10686⟩, ⟨1385,1386,10686,10687⟩, ⟨1386,1387,10687,10688⟩, ⟨1387,1388,10688,10689⟩, ⟨1388,1389,10689,10690⟩, ⟨1389,1390,10690,10691⟩, ⟨1390,1391,10691,10692⟩, ⟨1391,1392,10692,10693⟩, ⟨1392,1393,10693,10694⟩, ⟨1393,1394,10694,10695⟩, ⟨1394,1395,10695,10696⟩, ⟨1395,1396,10696,10697⟩, ⟨1396,1397,10697,10698⟩, ⟨1397,1398,10698,10699⟩, ⟨1398,1399,10699,10700⟩, ⟨1399,1400,10700,10702⟩, ⟨1400,1401,10702,10703⟩, ⟨1401,1402,10703,10704⟩, ⟨1402,1403,10704,10705⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1356 1403) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N104
