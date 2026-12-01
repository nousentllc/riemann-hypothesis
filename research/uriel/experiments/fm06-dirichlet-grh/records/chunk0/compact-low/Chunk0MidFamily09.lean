import FamilyRows
import Chunk0MidLift09
namespace FM06.Chunk0MidSum_91
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 91 entries 0 23 = (121627647073220081/53747200000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 91 entries 23 23 = (23431555061439103898331503/47131816787328000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 91 entries 0 46 = (42018704653407327554721868339/15223576822306944000000000000 : Rat) := by
  rw [terms_split 91 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 91 entries 46 23 = (3240412699898234889699/20840681505280000000000 : Rat) := by
  decide +kernel
theorem s_69_23 : terms 91 entries 69 23 = (31226042975617300091921/792702593766720000000000 : Rat) := by
  decide +kernel
theorem s_46_46 : terms 91 entries 46 46 = (110558226937121455441976187252193/567323567482883465479680000000000 : Rat) := by
  rw [terms_split 91 entries 46 23 23, s_46_23, s_69_23]
  decide +kernel
theorem s_0_92 : terms 91 entries 0 92 = (36517417991781128255438769075225996095967381479/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 91 entries 0 46 46, s_0_46, s_46_46]
  decide +kernel
theorem cesaro : cesLo 91 = (36517417991781128255438769075225996095967381479/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [ces_terms_cap 91 700 (by decide), primes_eq, entries_eq]
  exact s_0_92
end FM06.Chunk0MidSum_91
namespace FM06.Lower.C0.Chunk0Mid.N91
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨91, (10002777/1048576 : Rat), (5001389/524288 : Rat), (46184396623389/10240000000000 : Rat), (90217437751/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (36517417991781128255438769075225996095967381479/12357906811871729298164147983065984000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (542712581717/80000000000 : Rat)
theorem core_eq : coreData 91 = base := by
  unfold coreData; simp only [show 91<NP by decide,ite_true,FM06.Chunk0MidSum_91.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((309056908253+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,211079380014), (3,133027344817), (5,84694095051), (7,71369561939), (11,56450992302), (13,51705541750), (17,44852948573), (19,42268917531), (23,38153371785), (29,33663371313), (31,32465545066), (37,29478319684), (41,27863148979), (43,27142571615), (47,25842136123), (53,24173977078), (59,22769477390), (61,22346342207), (67,21198164864), (71,20513591730), (73,20193020556), (79,19304533338), (83,18766806737), (89,18029487005)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 851 883 309056908253 weights = [852, 858, 860, 864, 868, 870, 876, 880, 882] := by decide +kernel
theorem family (q : Nat) (lo : 851≤q) (hi : q<883) :
    sumDiv q (wList anchor) 0 ≤ 309056908253 ∨ Ankeny.Checker.checkGen q 91=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=309056908253) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q852.fallback
    · exact Q858.fallback
    · exact Q860.fallback
    · exact Q864.fallback
    · exact Q868.fallback
    · exact Q870.fallback
    · exact Q876.fallback
    · exact Q880.fallback
    · exact Q882.fallback
def rowData : List FM06.LowerRows.Row := [⟨851,852,9966,9968⟩, ⟨852,853,9968,9970⟩, ⟨853,854,9970,9971⟩, ⟨854,855,9971,9973⟩, ⟨855,856,9973,9975⟩, ⟨856,857,9975,9976⟩, ⟨857,858,9976,9978⟩, ⟨858,859,9978,9980⟩, ⟨859,860,9980,9982⟩, ⟨860,861,9982,9983⟩, ⟨861,862,9983,9985⟩, ⟨862,863,9985,9987⟩, ⟨863,864,9987,9989⟩, ⟨864,865,9989,9990⟩, ⟨865,866,9990,9992⟩, ⟨866,867,9992,9994⟩, ⟨867,868,9994,9995⟩, ⟨868,869,9995,9997⟩, ⟨869,870,9997,9999⟩, ⟨870,871,9999,10000⟩, ⟨871,872,10000,10002⟩, ⟨872,873,10002,10004⟩, ⟨873,874,10004,10006⟩, ⟨874,875,10006,10007⟩, ⟨875,876,10007,10009⟩, ⟨876,877,10009,10011⟩, ⟨877,878,10011,10012⟩, ⟨878,879,10012,10014⟩, ⟨879,880,10014,10016⟩, ⟨880,881,10016,10017⟩, ⟨881,882,10017,10019⟩, ⟨882,883,10019,10021⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 851 883) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N91
namespace FM06.Chunk0MidSum_92
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 92 entries 0 23 = (156815693508647556833/69226393600000000000 : Rat) := by
  decide +kernel
theorem s_23_23 : terms 92 entries 23 23 = (2072003790147722298424489/4143456420864000000000000 : Rat) := by
  decide +kernel
theorem s_0_46 : terms 92 entries 0 46 = (336785131656804020908080223487/121788614578455552000000000000 : Rat) := by
  rw [terms_split 92 entries 0 23 23, s_0_23, s_23_23]
  decide +kernel
theorem s_46_23 : terms 92 entries 46 23 = (18667758676521825574569/117990319906816000000000 : Rat) := by
  decide +kernel
theorem s_69_24 : terms 92 entries 69 24 = (13505592274084199583019/320565444512256000000000 : Rat) := by
  decide +kernel
theorem s_46_47 : terms 92 entries 46 47 = (643492485660407615903417730748843/3211924197441555619946496000000000 : Rat) := by
  rw [terms_split 92 entries 46 23 24, s_46_23, s_69_24]
  decide +kernel
theorem s_0_93 : terms 92 entries 0 93 = (146597899383135066536597833784563836442005010391/49431627247486917192656591932263936000000000000 : Rat) := by
  rw [terms_split 92 entries 0 46 47, s_0_46, s_46_47]
  decide +kernel
theorem cesaro : cesLo 92 = (146597899383135066536597833784563836442005010391/49431627247486917192656591932263936000000000000 : Rat) := by
  rw [ces_terms_cap 92 700 (by decide), primes_eq, entries_eq]
  exact s_0_93
end FM06.Chunk0MidSum_92
namespace FM06.Lower.C0.Chunk0Mid.N92
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨92, (10057587/1048576 : Rat), (2514397/262144 : Rat), (1157555791101/256000000000 : Rat), (723580674207/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (146597899383135066536597833784563836442005010391/49431627247486917192656591932263936000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (272818398193/40000000000 : Rat)
theorem core_eq : coreData 92 = base := by
  unfold coreData; simp only [show 92<NP by decide,ite_true,FM06.Chunk0MidSum_92.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((311888445477+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,211935098294), (3,133631483476), (5,85057166932), (7,71689476769), (11,56722009559), (13,51960806111), (17,45085211912), (19,42492407928), (23,38362739975), (29,33857075525), (31,32655011646), (37,29657094524), (41,28036052147), (43,27312833946), (47,26007591675), (53,24333178902), (59,22923333702), (61,22498567976), (67,21345933593), (71,20658668200), (73,20336828198), (79,19444791006), (83,18904892472), (89,18164563327)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 883 916 311888445477 weights = [888, 890, 894, 900, 906, 910, 912] := by decide +kernel
theorem family (q : Nat) (lo : 883≤q) (hi : q<916) :
    sumDiv q (wList anchor) 0 ≤ 311888445477 ∨ Ankeny.Checker.checkGen q 92=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=311888445477) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q888.fallback
    · exact Q890.fallback
    · exact Q894.fallback
    · exact Q900.fallback
    · exact Q906.fallback
    · exact Q910.fallback
    · exact Q912.fallback
def rowData : List FM06.LowerRows.Row := [⟨883,884,10021,10022⟩, ⟨884,885,10022,10024⟩, ⟨885,886,10024,10026⟩, ⟨886,887,10026,10027⟩, ⟨887,888,10027,10029⟩, ⟨888,889,10029,10031⟩, ⟨889,890,10031,10032⟩, ⟨890,891,10032,10034⟩, ⟨891,892,10034,10036⟩, ⟨892,893,10036,10037⟩, ⟨893,894,10037,10039⟩, ⟨894,895,10039,10041⟩, ⟨895,896,10041,10042⟩, ⟨896,897,10042,10044⟩, ⟨897,898,10044,10046⟩, ⟨898,899,10046,10047⟩, ⟨899,900,10047,10049⟩, ⟨900,901,10049,10050⟩, ⟨901,902,10050,10052⟩, ⟨902,903,10052,10054⟩, ⟨903,904,10054,10055⟩, ⟨904,905,10055,10057⟩, ⟨905,906,10057,10059⟩, ⟨906,907,10059,10060⟩, ⟨907,908,10060,10062⟩, ⟨908,909,10062,10064⟩, ⟨909,910,10064,10065⟩, ⟨910,911,10065,10067⟩, ⟨911,912,10067,10068⟩, ⟨912,913,10068,10070⟩, ⟨913,914,10070,10072⟩, ⟨914,915,10072,10073⟩, ⟨915,916,10073,10075⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 883 916) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N92
namespace FM06.Chunk0MidSum_93
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_23 : terms 93 entries 0 23 = (213276565384425713/94057600000000000 : Rat) := by
  decide +kernel
theorem s_23_24 : terms 93 entries 23 24 = (4069981873648943038547/8092688322000000000000 : Rat) := by
  decide +kernel
theorem s_0_47 : terms 93 entries 0 47 = (5271983742804335582535154733/1902947102788368000000000000 : Rat) := by
  rw [terms_split 93 entries 0 23 24, s_0_23, s_23_24]
  decide +kernel
theorem s_47_23 : terms 93 entries 47 23 = (15991005194677946472353/99394019486720000000000 : Rat) := by
  decide +kernel
theorem s_70_24 : terms 93 entries 70 24 = (6050319732467282970529/135020771465760000000000 : Rat) := by
  decide +kernel
theorem s_47_47 : terms 93 entries 47 47 = (556549083727445901109807344071171/2705697014149136527672320000000000 : Rat) := by
  rw [terms_split 93 entries 47 23 24, s_47_23, s_70_24]
  decide +kernel
theorem s_0_94 : terms 93 entries 0 94 = (36778691767442262252027659873595385286012889929/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [terms_split 93 entries 0 47 47, s_0_47, s_47_47]
  decide +kernel
theorem cesaro : cesLo 93 = (36778691767442262252027659873595385286012889929/12357906811871729298164147983065984000000000000 : Rat) := by
  rw [ces_terms_cap 93 700 (by decide), primes_eq, entries_eq]
  exact s_0_94
end FM06.Chunk0MidSum_93
namespace FM06.Lower.C0.Chunk0Mid.N93
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨93, (2528025/262144 : Rat), (10112101/1048576 : Rat), (5801641899111/1280000000000 : Rat), (725313542159/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (36778691767442262252027659873595385286012889929/12357906811871729298164147983065984000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (109712202211/16000000000 : Rat)
theorem core_eq : coreData 93 = base := by
  unfold coreData; simp only [show 93<NP by decide,ite_true,FM06.Chunk0MidSum_93.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((314694098025+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,212763425313), (3,134212518690), (5,85407933706), (7,71997969827), (11,56982689231), (13,52206107437), (17,45308087194), (19,42706739874), (23,38563334419), (29,34042455028), (31,32836280145), (37,29827999684), (41,28201272872), (43,27475499346), (47,26165608792), (53,24485154514), (59,23070149853), (61,22643811769), (67,21486880447), (71,20797021606), (73,20473959715), (79,19578505698), (83,19036517822), (89,18293295171)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 916 950 314694098025 weights = [918, 920, 924, 930, 936, 940, 942, 948] := by decide +kernel
theorem family (q : Nat) (lo : 916≤q) (hi : q<950) :
    sumDiv q (wList anchor) 0 ≤ 314694098025 ∨ Ankeny.Checker.checkGen q 93=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=314694098025) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q918.fallback
    · exact Q920.fallback
    · exact Q924.fallback
    · exact Q930.fallback
    · exact Q936.fallback
    · exact Q940.fallback
    · exact Q942.fallback
    · exact Q948.fallback
def rowData : List FM06.LowerRows.Row := [⟨916,917,10075,10076⟩, ⟨917,918,10076,10078⟩, ⟨918,919,10078,10080⟩, ⟨919,920,10080,10081⟩, ⟨920,921,10081,10083⟩, ⟨921,922,10083,10084⟩, ⟨922,923,10084,10086⟩, ⟨923,924,10086,10088⟩, ⟨924,925,10088,10089⟩, ⟨925,926,10089,10091⟩, ⟨926,927,10091,10092⟩, ⟨927,928,10092,10094⟩, ⟨928,929,10094,10096⟩, ⟨929,930,10096,10097⟩, ⟨930,931,10097,10099⟩, ⟨931,932,10099,10100⟩, ⟨932,933,10100,10102⟩, ⟨933,934,10102,10104⟩, ⟨934,935,10104,10105⟩, ⟨935,936,10105,10107⟩, ⟨936,937,10107,10108⟩, ⟨937,938,10108,10110⟩, ⟨938,939,10110,10111⟩, ⟨939,940,10111,10113⟩, ⟨940,941,10113,10115⟩, ⟨941,942,10115,10116⟩, ⟨942,943,10116,10118⟩, ⟨943,944,10118,10119⟩, ⟨944,945,10119,10121⟩, ⟨945,946,10121,10122⟩, ⟨946,947,10122,10124⟩, ⟨947,948,10124,10126⟩, ⟨948,949,10126,10127⟩, ⟨949,950,10127,10129⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 916 950) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Mid.N93
