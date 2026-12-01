import FamilyRows
import Chunk0Lift04
namespace FM06.LowerSum0_108
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 108 entries 0 27 = (15283302319069080683119/6230375424000000000000 : Rat) := by
  decide +kernel
theorem s_27_27 : terms 108 entries 27 27 = (342984438701815801408229/701775412498944000000000 : Rat) := by
  decide +kernel
theorem s_0_54 : terms 108 entries 0 54 = (132919638796017269948860941792227/45183576008607009792000000000000 : Rat) := by
  rw [terms_split 108 entries 0 27 27, s_0_27, s_27_27]
  decide +kernel
theorem s_54_27 : terms 108 entries 54 27 = (115967462801768479814799/808825608445952000000000 : Rat) := by
  decide +kernel
theorem s_81_28 : terms 108 entries 81 28 = (10243621772174222680045459/294025276373852160000000000 : Rat) := by
  decide +kernel
theorem s_54_55 : terms 108 entries 54 55 = (646708204852804775718189997163829203/3628771561608431528680197120000000000 : Rat) := by
  rw [terms_split 108 entries 54 27 28, s_54_27, s_81_28]
  decide +kernel
theorem s_0_109 : terms 108 entries 0 109 = (33304400688255777703654137905712067317894788424404492159/10674536176549877641966977064037311552625664000000000000 : Rat) := by
  rw [terms_split 108 entries 0 54 55, s_0_54, s_54_55]
  decide +kernel
theorem cesaro : cesLo 108 = (33304400688255777703654137905712067317894788424404492159/10674536176549877641966977064037311552625664000000000000 : Rat) := by
  rw [ces_terms_cap 108 700 (by decide), primes_eq, entries_eq]
  exact s_0_109
end FM06.LowerSum0_108
namespace FM06.Lower.C0.N108
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨108, (10897121/1048576 : Rat), (5448561/524288 : Rat), (47944990461351/10240000000000 : Rat), (374624390373/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (33304400688255777703654137905712067317894788424404492159/10674536176549877641966977064037311552625664000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (295345681569/40000000000 : Rat)
theorem core_eq : coreData 108 = base := by
  unfold coreData; simp only [show 108<NP by decide,ite_true,FM06.LowerSum0_108.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((355823746394+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,224615380186), (3,142507160646), (5,90422057708), (7,76405369660), (11,60704962035), (13,55708356280), (17,48489851300), (19,45766550431), (23,41427247446), (29,36689700045), (31,35425051267), (37,32269484469), (41,30562061220), (43,29800029639), (47,28424221849), (53,26658173713), (59,25170134119), (61,24721557752), (67,23503867851), (71,22777365970), (73,22437044948), (79,21493352896), (83,20921883284), (89,20137851586), (97,19206978774), (101,18782257366), (103,18581893518), (107,18191594097)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1555 1609 355823746394 weights = [1560, 1566, 1572, 1578, 1584, 1590, 1596, 1602, 1608] := by decide +kernel
theorem family (q : Nat) (lo : 1555≤q) (hi : q<1609) :
    sumDiv q (wList anchor) 0 ≤ 355823746394 ∨ Ankeny.Checker.checkGen q 108=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=355823746394) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1560.fallback
    · exact Q1566.fallback
    · exact Q1572.fallback
    · exact Q1578.fallback
    · exact Q1584.fallback
    · exact Q1590.fallback
    · exact Q1596.fallback
    · exact Q1602.fallback
    · exact Q1608.fallback
def rowData : List FM06.LowerRows.Row := [⟨1555,1556,10857,10858⟩, ⟨1556,1557,10858,10859⟩, ⟨1557,1558,10859,10860⟩, ⟨1558,1559,10860,10860⟩, ⟨1559,1560,10860,10861⟩, ⟨1560,1561,10861,10862⟩, ⟨1561,1562,10862,10863⟩, ⟨1562,1563,10863,10864⟩, ⟨1563,1564,10864,10865⟩, ⟨1564,1565,10865,10866⟩, ⟨1565,1566,10866,10867⟩, ⟨1566,1567,10867,10868⟩, ⟨1567,1568,10868,10869⟩, ⟨1568,1569,10869,10870⟩, ⟨1569,1570,10870,10871⟩, ⟨1570,1571,10871,10872⟩, ⟨1571,1572,10872,10873⟩, ⟨1572,1573,10873,10874⟩, ⟨1573,1574,10874,10875⟩, ⟨1574,1575,10875,10876⟩, ⟨1575,1576,10876,10876⟩, ⟨1576,1577,10876,10877⟩, ⟨1577,1578,10877,10878⟩, ⟨1578,1579,10878,10879⟩, ⟨1579,1580,10879,10880⟩, ⟨1580,1581,10880,10881⟩, ⟨1581,1582,10881,10882⟩, ⟨1582,1583,10882,10883⟩, ⟨1583,1584,10883,10884⟩, ⟨1584,1585,10884,10885⟩, ⟨1585,1586,10885,10886⟩, ⟨1586,1587,10886,10887⟩, ⟨1587,1588,10887,10888⟩, ⟨1588,1589,10888,10889⟩, ⟨1589,1590,10889,10890⟩, ⟨1590,1591,10890,10890⟩, ⟨1591,1592,10890,10891⟩, ⟨1592,1593,10891,10892⟩, ⟨1593,1594,10892,10893⟩, ⟨1594,1595,10893,10894⟩, ⟨1595,1596,10894,10895⟩, ⟨1596,1597,10895,10896⟩, ⟨1597,1598,10896,10897⟩, ⟨1598,1599,10897,10898⟩, ⟨1599,1600,10898,10899⟩, ⟨1600,1601,10899,10900⟩, ⟨1601,1602,10900,10901⟩, ⟨1602,1603,10901,10902⟩, ⟨1603,1604,10902,10902⟩, ⟨1604,1605,10902,10903⟩, ⟨1605,1606,10903,10904⟩, ⟨1606,1607,10904,10905⟩, ⟨1607,1608,10905,10906⟩, ⟨1608,1609,10906,10907⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1555 1609) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N108
namespace FM06.LowerSum0_109
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 109 entries 0 27 = (11578228631607690686009/4716048064000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 109 entries 27 28 = (125255396347690927273749317/254978399874616320000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 109 entries 0 55 = (1813825298636589712453345601012471/615626223117270508416000000000000 : Rat) := by
  rw [terms_split 109 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_27 : terms 109 entries 55 27 = (18481485996060310732415689/123977800294606080000000000 : Rat) := by
  decide +kernel
theorem s_82_28 : terms 109 entries 82 28 = (15034582931170244785552053/445121598954859520000000000 : Rat) := by
  decide +kernel
theorem s_55_55 : terms 109 entries 55 55 = (72322700098778153529497441444177510101/395536100215319036626141486080000000000 : Rat) := by
  rw [terms_split 109 entries 55 27 28, s_55_27, s_82_28]
  decide +kernel
theorem s_0_110 : terms 109 entries 0 110 = (56888284818937022877346726471164156318902639511004440079/18180069425686510358975007812188546238065584000000000000 : Rat) := by
  rw [terms_split 109 entries 0 55 55, s_0_55, s_55_55]
  decide +kernel
theorem cesaro : cesLo 109 = (56888284818937022877346726471164156318902639511004440079/18180069425686510358975007812188546238065584000000000000 : Rat) := by
  rw [ces_terms_cap 109 700 (by decide), primes_eq, entries_eq]
  exact s_0_110
end FM06.LowerSum0_109
namespace FM06.Lower.C0.N109
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨109, (5473727/524288 : Rat), (10947455/1048576 : Rat), (4803509959479/1024000000000 : Rat), (750656735957/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (56888284818937022877346726471164156318902639511004440079/18180069425686510358975007812188546238065584000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (593398969313/80000000000 : Rat)
theorem core_eq : coreData 109 = base := by
  unfold coreData; simp only [show 109<NP by decide,ite_true,FM06.LowerSum0_109.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((358563600885+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,225353480172), (3,143019574192), (5,90733487150), (7,76678492816), (11,60934950684), (13,55924529628), (17,48685942751), (19,45955015339), (23,41603483938), (29,36852444660), (31,35584162370), (37,32419456618), (41,30707036516), (43,29942761723), (47,28562880034), (53,26791550931), (59,25299012210), (61,24849068069), (67,23627642778), (71,22898891275), (73,22557511228), (79,21610862027), (83,21037586790), (89,20251057950), (97,19317187345), (101,18891084512), (103,18690068159), (107,18298486872), (109,18112483226)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1609 1664 358563600885 weights = [1610, 1614, 1620, 1626, 1632, 1638, 1644, 1650, 1656, 1662] := by decide +kernel
theorem family (q : Nat) (lo : 1609≤q) (hi : q<1664) :
    sumDiv q (wList anchor) 0 ≤ 358563600885 ∨ Ankeny.Checker.checkGen q 109=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=358563600885) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1610.fallback
    · exact Q1614.fallback
    · exact Q1620.fallback
    · exact Q1626.fallback
    · exact Q1632.fallback
    · exact Q1638.fallback
    · exact Q1644.fallback
    · exact Q1650.fallback
    · exact Q1656.fallback
    · exact Q1662.fallback
def rowData : List FM06.LowerRows.Row := [⟨1609,1610,10907,10908⟩, ⟨1610,1611,10908,10909⟩, ⟨1611,1612,10909,10910⟩, ⟨1612,1613,10910,10911⟩, ⟨1613,1614,10911,10912⟩, ⟨1614,1615,10912,10913⟩, ⟨1615,1616,10913,10914⟩, ⟨1616,1617,10914,10914⟩, ⟨1617,1618,10914,10915⟩, ⟨1618,1619,10915,10916⟩, ⟨1619,1620,10916,10917⟩, ⟨1620,1621,10917,10918⟩, ⟨1621,1622,10918,10919⟩, ⟨1622,1623,10919,10920⟩, ⟨1623,1624,10920,10921⟩, ⟨1624,1625,10921,10922⟩, ⟨1625,1626,10922,10923⟩, ⟨1626,1627,10923,10924⟩, ⟨1627,1628,10924,10924⟩, ⟨1628,1629,10924,10925⟩, ⟨1629,1630,10925,10926⟩, ⟨1630,1631,10926,10927⟩, ⟨1631,1632,10927,10928⟩, ⟨1632,1633,10928,10929⟩, ⟨1633,1634,10929,10930⟩, ⟨1634,1635,10930,10931⟩, ⟨1635,1636,10931,10932⟩, ⟨1636,1637,10932,10933⟩, ⟨1637,1638,10933,10933⟩, ⟨1638,1639,10933,10934⟩, ⟨1639,1640,10934,10935⟩, ⟨1640,1641,10935,10936⟩, ⟨1641,1642,10936,10937⟩, ⟨1642,1643,10937,10938⟩, ⟨1643,1644,10938,10939⟩, ⟨1644,1645,10939,10940⟩, ⟨1645,1646,10940,10941⟩, ⟨1646,1647,10941,10942⟩, ⟨1647,1648,10942,10942⟩, ⟨1648,1649,10942,10943⟩, ⟨1649,1650,10943,10944⟩, ⟨1650,1651,10944,10945⟩, ⟨1651,1652,10945,10946⟩, ⟨1652,1653,10946,10947⟩, ⟨1653,1654,10947,10948⟩, ⟨1654,1655,10948,10949⟩, ⟨1655,1656,10949,10950⟩, ⟨1656,1657,10950,10951⟩, ⟨1657,1658,10951,10951⟩, ⟨1658,1659,10951,10952⟩, ⟨1659,1660,10952,10953⟩, ⟨1660,1661,10953,10954⟩, ⟨1661,1662,10954,10955⟩, ⟨1662,1663,10955,10956⟩, ⟨1663,1664,10956,10957⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1609 1664) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N109
namespace FM06.LowerSum0_110
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_27 : terms 110 entries 0 27 = (9355184419130856687743/3807451648000000000000 : Rat) := by
  decide +kernel
theorem s_27_28 : terms 110 entries 27 28 = (63518197381364083020268097/128658825624806400000000000 : Rat) := by
  decide +kernel
theorem s_0_55 : terms 110 entries 0 55 = (733294189410778512238827395131951/248509668047338553856000000000000 : Rat) := by
  rw [terms_split 110 entries 0 27 28, s_0_27, s_27_28]
  decide +kernel
theorem s_55_28 : terms 110 entries 55 28 = (37867778836862046900558493/250230422612966400000000000 : Rat) := by
  decide +kernel
theorem s_83_28 : terms 110 entries 83 28 = (1784868379489634074232478729/48963375885034547200000000000 : Rat) := by
  decide +kernel
theorem s_55_56 : terms 110 entries 55 56 = (8170321939022884751711451931669506984947/43508971023685094028875563468800000000000 : Rat) := by
  rw [terms_split 110 entries 55 28 28, s_55_28, s_83_28]
  decide +kernel
theorem s_0_111 : terms 110 entries 0 111 = (20084800918452104499660293158832907174988193670815997272773/6399384437841651646359202749890368275799085568000000000000 : Rat) := by
  rw [terms_split 110 entries 0 55 56, s_0_55, s_55_56]
  decide +kernel
theorem cesaro : cesLo 110 = (20084800918452104499660293158832907174988193670815997272773/6399384437841651646359202749890368275799085568000000000000 : Rat) := by
  rw [ces_terms_cap 110 700 (by decide), primes_eq, entries_eq]
  exact s_0_111
end FM06.LowerSum0_110
namespace FM06.Lower.C0.N110
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨110, (10997557/1048576 : Rat), (5498779/524288 : Rat), (1504129381251/320000000000 : Rat), (150434599083/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (20084800918452104499660293158832907174988193670815997272773/6399384437841651646359202749890368275799085568000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1192104846729/160000000000 : Rat)
theorem core_eq : coreData 110 = base := by
  unfold coreData; simp only [show 110<NP by decide,ite_true,FM06.LowerSum0_110.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((361365983016+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,226119032825), (3,143556567929), (5,91057510731), (7,76963539858), (11,61176009729), (13,56151469892), (17,48892326291), (19,46153579604), (23,41789492495), (29,37024573109), (31,35752546468), (37,32578412046), (41,30860828213), (43,30094233685), (47,28710135595), (53,26933333339), (59,25436125968), (61,24984760724), (67,23759453080), (71,23028360814), (73,22685878368), (79,21736148608), (83,21160990973), (89,20371856950), (97,19434855799), (101,19007309019), (103,18805610941), (107,18412688567), (109,18226046613)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 1664 1720 361365983016 weights = [1668, 1674, 1680, 1686, 1690, 1692, 1694, 1698, 1700, 1704, 1710, 1716] := by decide +kernel
theorem family (q : Nat) (lo : 1664≤q) (hi : q<1720) :
    sumDiv q (wList anchor) 0 ≤ 361365983016 ∨ Ankeny.Checker.checkGen q 110=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=361365983016) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q1668.fallback
    · exact Q1674.fallback
    · exact Q1680.fallback
    · exact Q1686.fallback
    · exact Q1690.fallback
    · exact Q1692.fallback
    · exact Q1694.fallback
    · exact Q1698.fallback
    · exact Q1700.fallback
    · exact Q1704.fallback
    · exact Q1710.fallback
    · exact Q1716.fallback
def rowData : List FM06.LowerRows.Row := [⟨1664,1665,10957,10958⟩, ⟨1665,1666,10958,10959⟩, ⟨1666,1667,10959,10959⟩, ⟨1667,1668,10959,10960⟩, ⟨1668,1669,10960,10961⟩, ⟨1669,1670,10961,10962⟩, ⟨1670,1671,10962,10963⟩, ⟨1671,1672,10963,10964⟩, ⟨1672,1673,10964,10965⟩, ⟨1673,1674,10965,10966⟩, ⟨1674,1675,10966,10966⟩, ⟨1675,1676,10966,10967⟩, ⟨1676,1677,10967,10968⟩, ⟨1677,1678,10968,10969⟩, ⟨1678,1679,10969,10970⟩, ⟨1679,1680,10970,10971⟩, ⟨1680,1681,10971,10972⟩, ⟨1681,1682,10972,10973⟩, ⟨1682,1683,10973,10974⟩, ⟨1683,1684,10974,10974⟩, ⟨1684,1685,10974,10975⟩, ⟨1685,1686,10975,10976⟩, ⟨1686,1687,10976,10977⟩, ⟨1687,1688,10977,10978⟩, ⟨1688,1689,10978,10979⟩, ⟨1689,1690,10979,10980⟩, ⟨1690,1691,10980,10981⟩, ⟨1691,1692,10981,10981⟩, ⟨1692,1693,10981,10982⟩, ⟨1693,1694,10982,10983⟩, ⟨1694,1695,10983,10984⟩, ⟨1695,1696,10984,10985⟩, ⟨1696,1697,10985,10986⟩, ⟨1697,1698,10986,10987⟩, ⟨1698,1699,10987,10988⟩, ⟨1699,1700,10988,10988⟩, ⟨1700,1701,10988,10989⟩, ⟨1701,1702,10989,10990⟩, ⟨1702,1703,10990,10991⟩, ⟨1703,1704,10991,10992⟩, ⟨1704,1705,10992,10993⟩, ⟨1705,1706,10993,10994⟩, ⟨1706,1707,10994,10994⟩, ⟨1707,1708,10994,10995⟩, ⟨1708,1709,10995,10996⟩, ⟨1709,1710,10996,10997⟩, ⟨1710,1711,10997,10998⟩, ⟨1711,1712,10998,10999⟩, ⟨1712,1713,10999,11000⟩, ⟨1713,1714,11000,11000⟩, ⟨1714,1715,11000,11001⟩, ⟨1715,1716,11001,11002⟩, ⟨1716,1717,11002,11003⟩, ⟨1717,1718,11003,11004⟩, ⟨1718,1719,11004,11005⟩, ⟨1719,1720,11005,11006⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 1664 1720) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.N110
