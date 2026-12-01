import FamilyRows
import Chunk0Lift03
namespace FM06.LowerSum0_105
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 105 entries 0 26 = (52929624106591285673/21633248000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 105 entries 26 27 = (97951244083207296846023/220684091980800000000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 105 entries 0 53 = (308029678348408848194011040263/106565037756148608000000000000 : Rat) := by
  rw [terms_split 105 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_26 : terms 105 entries 53 26 = (1897996458505916309586859/11870027718886400000000000 : Rat) := by
  decide +kernel
theorem s_79_27 : terms 105 entries 79 27 = (39724224904220282146289281/949742861184230400000000000 : Rat) := by
  decide +kernel
theorem s_53_53 : terms 105 entries 53 53 = (634524619906059594099343948983278863/3145500582609177797056899840000000000 : Rat) := by
  rw [terms_split 105 entries 53 26 27, s_53_26, s_79_27]
  decide +kernel
theorem s_0_106 : terms 105 entries 0 106 = (38561222945808510301552758129296729912118988701394009/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [terms_split 105 entries 0 53 53, s_0_53, s_53_53]
  decide +kernel
theorem cesaro : cesLo 105 = (38561222945808510301552758129296729912118988701394009/12470252542698455189213758252380036860544000000000000 : Rat) := by
  rw [ces_terms_cap 105 700 (by decide), primes_eq, entries_eq]
  exact s_0_106
end FM06.LowerSum0_105
namespace FM06.Lower.C0.N105
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨105, (5372353/524288 : Rat), (10744707/1048576 : Rat), (76246189833/16384000000 : Rat), (186175000593/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (38561222945808510301552758129296729912118988701394009/12470252542698455189213758252380036860544000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1165028784979/160000000000 : Rat)
theorem core_eq : coreData 105 = base := by
  unfold coreData; simp only [show 105<NP by decide,ite_true,FM06.LowerSum0_105.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((347626787036+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,222314244097), (3,140897497045), (5,89448847090), (7,75549967220), (11,59982474770), (13,55028518382), (17,47872096512), (19,45172405500), (23,40871006362), (29,36175349998), (31,34921999367), (37,31794878084), (41,30103029970), (43,29347994658), (47,27984902020), (53,26235355952), (59,24761390451), (61,24317097417), (67,23111108753), (71,22391660772), (73,22054661648), (79,21120251436), (83,20554452994), (89,19778269282), (97,18856825872), (101,18436453185), (103,18238142606)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1403 1453 347626787036 weights = [1404, 1410, 1416, 1422, 1428, 1430, 1434, 1440, 1446, 1450, 1452] := by decide +kernel
theorem family (q : Nat) (lo : 1403≤q) (hi : q<1453) :
    sumDiv q (wList anchor) 0 ≤ 347626787036 ∨ Ankeny.Checker.checkGen q 105=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=347626787036) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1404.fallback
    · exact Q1410.fallback
    · exact Q1416.fallback
    · exact Q1422.fallback
    · exact Q1428.fallback
    · exact Q1430.fallback
    · exact Q1434.fallback
    · exact Q1440.fallback
    · exact Q1446.fallback
    · exact Q1450.fallback
    · exact Q1452.fallback
def rowData : List FM06.LowerRows.Row := [⟨1403,1404,10705,10706⟩, ⟨1404,1405,10706,10707⟩, ⟨1405,1406,10707,10708⟩, ⟨1406,1407,10708,10709⟩, ⟨1407,1408,10709,10710⟩, ⟨1408,1409,10710,10711⟩, ⟨1409,1410,10711,10712⟩, ⟨1410,1411,10712,10713⟩, ⟨1411,1412,10713,10714⟩, ⟨1412,1413,10714,10715⟩, ⟨1413,1414,10715,10716⟩, ⟨1414,1415,10716,10717⟩, ⟨1415,1416,10717,10718⟩, ⟨1416,1417,10718,10719⟩, ⟨1417,1418,10719,10720⟩, ⟨1418,1419,10720,10721⟩, ⟨1419,1420,10721,10722⟩, ⟨1420,1421,10722,10724⟩, ⟨1421,1422,10724,10725⟩, ⟨1422,1423,10725,10726⟩, ⟨1423,1424,10726,10727⟩, ⟨1424,1425,10727,10728⟩, ⟨1425,1426,10728,10729⟩, ⟨1426,1427,10729,10730⟩, ⟨1427,1428,10730,10731⟩, ⟨1428,1429,10731,10732⟩, ⟨1429,1430,10732,10733⟩, ⟨1430,1431,10733,10734⟩, ⟨1431,1432,10734,10735⟩, ⟨1432,1433,10735,10736⟩, ⟨1433,1434,10736,10737⟩, ⟨1434,1435,10737,10738⟩, ⟨1435,1436,10738,10739⟩, ⟨1436,1437,10739,10740⟩, ⟨1437,1438,10740,10741⟩, ⟨1438,1439,10741,10742⟩, ⟨1439,1440,10742,10743⟩, ⟨1440,1441,10743,10744⟩, ⟨1441,1442,10744,10745⟩, ⟨1442,1443,10745,10746⟩, ⟨1443,1444,10746,10747⟩, ⟨1444,1445,10747,10748⟩, ⟨1445,1446,10748,10749⟩, ⟨1446,1447,10749,10750⟩, ⟨1447,1448,10750,10751⟩, ⟨1448,1449,10751,10752⟩, ⟨1449,1450,10752,10753⟩, ⟨1450,1451,10753,10754⟩, ⟨1451,1452,10754,10755⟩, ⟨1452,1453,10755,10756⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1403 1453) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N105
namespace FM06.LowerSum0_106
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_26 : terms 106 entries 0 26 = (44923891818760200659999/18344994304000000000000 : Rat) := by
  decide +kernel
theorem s_26_27 : terms 106 entries 26 27 = (4174547497909078140287639/9357005499985920000000000 : Rat) := by
  decide +kernel
theorem s_0_53 : terms 106 entries 0 53 = (32701363561572868590049971818263/11295894002151752448000000000000 : Rat) := by
  rw [terms_split 106 entries 0 26 27, s_0_26, s_26_27]
  decide +kernel
theorem s_53_27 : terms 106 entries 53 27 = (9446292561792393474153909/53584696559544320000000000 : Rat) := by
  decide +kernel
theorem s_80_27 : terms 106 entries 80 27 = (551093102673112740847633/18204836037166080000000000 : Rat) := by
  decide +kernel
theorem s_53_54 : terms 106 entries 53 54 = (742549984998999864694086965069646023/3594857808696203196636456960000000000 : Rat) := by
  rw [terms_split 106 entries 53 27 27, s_53_27, s_80_27]
  decide +kernel
theorem s_0_107 : terms 106 entries 0 107 = (19338473810341395437705720976625844815610011669702157/6235126271349227594606879126190018430272000000000000 : Rat) := by
  rw [terms_split 106 entries 0 53 54, s_0_53, s_53_54]
  decide +kernel
theorem cesaro : cesLo 106 = (19338473810341395437705720976625844815610011669702157/6235126271349227594606879126190018430272000000000000 : Rat) := by
  rw [ces_terms_cap 106 700 (by decide), primes_eq, entries_eq]
  exact s_0_107
end FM06.LowerSum0_106
namespace FM06.Lower.C0.N106
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨106, (5397875/524288 : Rat), (10795751/1048576 : Rat), (47750909250867/10240000000000 : Rat), (74621626183/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (19338473810341395437705720976625844815610011669702157/6235126271349227594606879126190018430272000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1170443997329/160000000000 : Rat)
theorem core_eq : coreData 106 = base := by
  unfold coreData; simp only [show 106<NP by decide,ite_true,FM06.LowerSum0_106.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((350391556909+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,223081782622), (3,141433891892), (5,89773374333), (7,75835126243), (11,60223221738), (13,55255015932), (17,48077853242), (19,45370275176), (23,41056214794), (29,36346566549), (31,35089442546), (37,31952821483), (41,30255772214), (43,29498400644), (47,28131062203), (53,26376006154), (59,24897341623), (61,24451618559), (67,23241723388), (71,22519920551), (73,22181812474), (79,21244303798), (83,20676612269), (89,19897808913), (97,18973218121), (101,18551393961), (103,18352398049)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1453 1503 350391556909 weights = [1456, 1458, 1464, 1470, 1476, 1482, 1488, 1494, 1500] := by decide +kernel
theorem family (q : Nat) (lo : 1453≤q) (hi : q<1503) :
    sumDiv q (wList anchor) 0 ≤ 350391556909 ∨ Ankeny.Checker.checkGen q 106=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=350391556909) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1456.fallback
    · exact Q1458.fallback
    · exact Q1464.fallback
    · exact Q1470.fallback
    · exact Q1476.fallback
    · exact Q1482.fallback
    · exact Q1488.fallback
    · exact Q1494.fallback
    · exact Q1500.fallback
def rowData : List FM06.LowerRows.Row := [⟨1453,1454,10756,10757⟩, ⟨1454,1455,10757,10758⟩, ⟨1455,1456,10758,10759⟩, ⟨1456,1457,10759,10760⟩, ⟨1457,1458,10760,10762⟩, ⟨1458,1459,10762,10763⟩, ⟨1459,1460,10763,10764⟩, ⟨1460,1461,10764,10765⟩, ⟨1461,1462,10765,10766⟩, ⟨1462,1463,10766,10767⟩, ⟨1463,1464,10767,10768⟩, ⟨1464,1465,10768,10769⟩, ⟨1465,1466,10769,10770⟩, ⟨1466,1467,10770,10771⟩, ⟨1467,1468,10771,10772⟩, ⟨1468,1469,10772,10773⟩, ⟨1469,1470,10773,10774⟩, ⟨1470,1471,10774,10775⟩, ⟨1471,1472,10775,10776⟩, ⟨1472,1473,10776,10777⟩, ⟨1473,1474,10777,10778⟩, ⟨1474,1475,10778,10779⟩, ⟨1475,1476,10779,10780⟩, ⟨1476,1477,10780,10781⟩, ⟨1477,1478,10781,10782⟩, ⟨1478,1479,10782,10783⟩, ⟨1479,1480,10783,10784⟩, ⟨1480,1481,10784,10785⟩, ⟨1481,1482,10785,10786⟩, ⟨1482,1483,10786,10787⟩, ⟨1483,1484,10787,10788⟩, ⟨1484,1485,10788,10789⟩, ⟨1485,1486,10789,10790⟩, ⟨1486,1487,10790,10791⟩, ⟨1487,1488,10791,10792⟩, ⟨1488,1489,10792,10793⟩, ⟨1489,1490,10793,10794⟩, ⟨1490,1491,10794,10795⟩, ⟨1491,1492,10795,10796⟩, ⟨1492,1493,10796,10797⟩, ⟨1493,1494,10797,10798⟩, ⟨1494,1495,10798,10799⟩, ⟨1495,1496,10799,10800⟩, ⟨1496,1497,10800,10801⟩, ⟨1497,1498,10801,10801⟩, ⟨1498,1499,10801,10802⟩, ⟨1499,1500,10802,10803⟩, ⟨1500,1501,10803,10804⟩, ⟨1501,1502,10804,10805⟩, ⟨1502,1503,10805,10806⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1453 1503) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N106
namespace FM06.LowerSum0_107
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 107 entries 0 27 = (22693449693991860677339/9259030144000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 107 entries 27 27 = (121693399517616449740175563/250299897124623360000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 107 entries 0 54 = (887502474427938288082949913688829/302165164557559377984000000000000 : Rat) := by
  rw [terms_split 107 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 107 entries 54 27 = (7633591916183763609891747/54090212564823040000000000 : Rat) := by
  decide +kernel
theorem s_81_27 : terms 107 entries 81 27 = (118980290043787906946023/3675315954673152000000000 : Rat) := by
  decide +kernel
theorem s_54_54 : terms 107 entries 54 54 = (629591328499324093697491569562706521/3628771561608431528680197120000000000 : Rat) := by
  rw [terms_split 107 entries 54 27 27, s_54_27, s_81_27]
  decide +kernel
theorem s_0_108 : terms 107 entries 0 108 = (4150584486274858083924186090513201561046151134307343623/1334317022068734705245872133004663944078208000000000000 : Rat) := by
  rw [terms_split 107 entries 0 54 54, s_0_54, s_54_54]
  decide +kernel
theorem cesaro : cesLo 107 = (4150584486274858083924186090513201561046151134307343623/1334317022068734705245872133004663944078208000000000000 : Rat) := by
  rw [ces_terms_cap 107 700 (by decide), primes_eq, entries_eq]
  exact s_0_108
end FM06.LowerSum0_107
namespace FM06.Lower.C0.N107
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨107, (5423277/524288 : Rat), (10846555/1048576 : Rat), (47847949856109/10240000000000 : Rat), (93466565161/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4150584486274858083924186090513201561046151134307343623/1334317022068734705245872133004663944078208000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (587983756963/80000000000 : Rat)
theorem core_eq : coreData 107 = base := by
  unfold coreData; simp only [show 107<NP by decide,ite_true,FM06.LowerSum0_107.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((353067566236+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,223848825936), (3,141970445861), (5,90097776891), (7,76120259598), (11,60464050241), (13,55481628043), (17,48283771073), (19,45568323087), (23,41241628141), (29,36518016271), (31,35257126234), (37,32111023367), (41,30408782405), (43,29649078752), (47,28277501942), (53,26516945222), (59,25033589341), (61,24586438503), (67,23372642932), (71,22648488802), (73,22309273429), (79,21368670815), (83,20799088900), (89,20017669557), (97,19089935639), (101,18666661909), (103,18466981575), (107,18078026601)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1503 1555 353067566236 weights = [1506, 1512, 1518, 1520, 1524, 1530, 1536, 1540, 1542, 1548, 1554] := by decide +kernel
theorem family (q : Nat) (lo : 1503≤q) (hi : q<1555) :
    sumDiv q (wList anchor) 0 ≤ 353067566236 ∨ Ankeny.Checker.checkGen q 107=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=353067566236) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1506.fallback
    · exact Q1512.fallback
    · exact Q1518.fallback
    · exact Q1520.fallback
    · exact Q1524.fallback
    · exact Q1530.fallback
    · exact Q1536.fallback
    · exact Q1540.fallback
    · exact Q1542.fallback
    · exact Q1548.fallback
    · exact Q1554.fallback
def rowData : List FM06.LowerRows.Row := [⟨1503,1504,10806,10807⟩, ⟨1504,1505,10807,10808⟩, ⟨1505,1506,10808,10809⟩, ⟨1506,1507,10809,10810⟩, ⟨1507,1508,10810,10811⟩, ⟨1508,1509,10811,10812⟩, ⟨1509,1510,10812,10813⟩, ⟨1510,1511,10813,10814⟩, ⟨1511,1512,10814,10815⟩, ⟨1512,1513,10815,10816⟩, ⟨1513,1514,10816,10817⟩, ⟨1514,1515,10817,10818⟩, ⟨1515,1516,10818,10819⟩, ⟨1516,1517,10819,10820⟩, ⟨1517,1518,10820,10821⟩, ⟨1518,1519,10821,10822⟩, ⟨1519,1520,10822,10823⟩, ⟨1520,1521,10823,10824⟩, ⟨1521,1522,10824,10825⟩, ⟨1522,1523,10825,10826⟩, ⟨1523,1524,10826,10827⟩, ⟨1524,1525,10827,10828⟩, ⟨1525,1526,10828,10829⟩, ⟨1526,1527,10829,10830⟩, ⟨1527,1528,10830,10831⟩, ⟨1528,1529,10831,10832⟩, ⟨1529,1530,10832,10833⟩, ⟨1530,1531,10833,10834⟩, ⟨1531,1532,10834,10835⟩, ⟨1532,1533,10835,10836⟩, ⟨1533,1534,10836,10837⟩, ⟨1534,1535,10837,10838⟩, ⟨1535,1536,10838,10839⟩, ⟨1536,1537,10839,10839⟩, ⟨1537,1538,10839,10840⟩, ⟨1538,1539,10840,10841⟩, ⟨1539,1540,10841,10842⟩, ⟨1540,1541,10842,10843⟩, ⟨1541,1542,10843,10844⟩, ⟨1542,1543,10844,10845⟩, ⟨1543,1544,10845,10846⟩, ⟨1544,1545,10846,10847⟩, ⟨1545,1546,10847,10848⟩, ⟨1546,1547,10848,10849⟩, ⟨1547,1548,10849,10850⟩, ⟨1548,1549,10850,10851⟩, ⟨1549,1550,10851,10852⟩, ⟨1550,1551,10852,10853⟩, ⟨1551,1552,10853,10854⟩, ⟨1552,1553,10854,10855⟩, ⟨1553,1554,10855,10856⟩, ⟨1554,1555,10856,10857⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1503 1555) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N107
