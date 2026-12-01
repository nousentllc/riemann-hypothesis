import EndpointBits
import FamilyTools
import Ces688
import Ces689
import Ces690
import Ces691
import Ces692
import Ces693
import Ces694
import Ces695
import Ces696
import Ces697
import Ces698
import Ces699
import Ces700
namespace W03Uniform.Families
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N688
def base : BD := ⟨688, (13751945/524288 : Rat), (27503891/1048576 : Rat), (16725641460639/2560000000000 : Rat), (1045460896291/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (10690011102509312803013007213430925977657527047889285263971065096675805357281904029542251565841280864825486797565294657971676921300331674644818276168202749272761428115074653217009936274217164165949447270223141128130966827997065320268051417498967258069069718011796056016857066995412679027555286221997280789131/2155700912311359107640538909368747559719433339608732756576518438444231528232107021161357519973260550975426678998676514516741322466060202395240733795302298863136974152376248462935981532211850776735031376554475513679453176845717806335119531834470391784552952457477942308700580966744877078316134400000000000000 : Rat)⟩
def anchor := endpoints base 0 (2968294497529/160000000000 : Rat)
theorem core_eq : coreData 688 = base := by
  unfold coreData
  simp only [show 688 < NP by decide, ite_true, C688.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b539 : blockOK 1024 113570441 113681349 = true := by
  have ha : logLo 113570441 1024 = (189929258874003/10240000000000 : Rat) := lo_bits Points.e113570441 (by decide +kernel)
  have hb : logHi 113681349 1024 = (2967861280541/160000000000 : Rat) := hi_bits Points.e113681349 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (189929258874003/10240000000000 : Rat) (2967861280541/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b540 : blockOK 1024 113681349 113792365 = true := by
  have ha : logLo 113681349 1024 = (94968095172903/5120000000000 : Rat) := lo_bits Points.e113681349 (by decide +kernel)
  have hb : logHi 113792365 1024 = (593615577807/32000000000 : Rat) := hi_bits Points.e113792365 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (94968095172903/5120000000000 : Rat) (593615577807/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b541 : blockOK 1024 113792365 113903490 = true := by
  have ha : logLo 113792365 1024 = (47487513322353/2560000000000 : Rat) := lo_bits Points.e113792365 (by decide +kernel)
  have hb : logHi 113903490 1024 = (1484093096641/80000000000 : Rat) := hi_bits Points.e113903490 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47487513322353/2560000000000 : Rat) (1484093096641/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b542 : blockOK 1024 113903490 114014723 = true := by
  have ha : logLo 113903490 1024 = (37991396952243/2048000000000 : Rat) := lo_bits Points.e113903490 (by decide +kernel)
  have hb : logHi 114014723 1024 = (2968294497529/160000000000 : Rat) := hi_bits Points.e114014723 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (37991396952243/2048000000000 : Rat) (2968294497529/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N688
namespace N689
def base : BD := ⟨689, (27523871/1048576 : Rat), (860121/32768 : Rat), (33458214393081/5120000000000 : Rat), (209135500957/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (334161248293559159814396448660685868915122489789343799312149232451317313831660007178250495788974617613073518176652450322441736288924478438847530220307019534311207105045400061333742403111776272753580612550527403562573275749302316461469807265692422898343271936184953305703229571190644902320319843481355342883/67365653509729972113766840917773361241232291862772898643016201201382235257253344411292422499164392217982083718708641078648166327064381324851272931103196839473030442261757764466749422881620336772969730517327359802482911776428681447972485369827199743267279764296185697146893155210777408697379200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2971110407951/160000000000 : Rat)
theorem core_eq : coreData 689 = base := by
  unfold coreData
  simp only [show 689 < NP by decide, ite_true, C689.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b553 : blockOK 1024 115133050 115245484 = true := by
  have ha : logLo 115133050 1024 = (190067888310063/10240000000000 : Rat) := lo_bits Points.e115133050 (by decide +kernel)
  have hb : logHi 115245484 1024 = (2970027365481/160000000000 : Rat) := hi_bits Points.e115245484 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190067888310063/10240000000000 : Rat) (2970027365481/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b554 : blockOK 1024 115245484 115358028 = true := by
  have ha : logLo 115245484 1024 = (95037409890933/5120000000000 : Rat) := lo_bits Points.e115245484 (by decide +kernel)
  have hb : logHi 115358028 1024 = (118809758959/6400000000 : Rat) := hi_bits Points.e115358028 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95037409890933/5120000000000 : Rat) (118809758959/6400000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b555 : blockOK 1024 115358028 115470682 = true := by
  have ha : logLo 115358028 1024 = (5940271335171/320000000000 : Rat) := lo_bits Points.e115358028 (by decide +kernel)
  have hb : logHi 115470682 1024 = (1485176139111/80000000000 : Rat) := hi_bits Points.e115470682 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (5940271335171/320000000000 : Rat) (1485176139111/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b556 : blockOK 1024 115470682 115583446 = true := by
  have ha : logLo 115470682 1024 = (7603824567891/409600000000 : Rat) := lo_bits Points.e115470682 (by decide +kernel)
  have hb : logHi 115583446 1024 = (742642221679/40000000000 : Rat) := hi_bits Points.e115583446 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (7603824567891/409600000000 : Rat) (742642221679/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b557 : blockOK 1024 115583446 115696320 = true := by
  have ha : logLo 115583446 1024 = (190109477140881/10240000000000 : Rat) := lo_bits Points.e115583446 (by decide +kernel)
  have hb : logHi 115696320 1024 = (2970677190963/160000000000 : Rat) := hi_bits Points.e115696320 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190109477140881/10240000000000 : Rat) (2970677190963/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b558 : blockOK 1024 115696320 115809304 = true := by
  have ha : logLo 115696320 1024 = (47529102153171/2560000000000 : Rat) := lo_bits Points.e115696320 (by decide +kernel)
  have hb : logHi 115809304 1024 = (2970893799457/160000000000 : Rat) := hi_bits Points.e115809304 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47529102153171/2560000000000 : Rat) (2970893799457/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b559 : blockOK 1024 115809304 115922399 = true := by
  have ha : logLo 115809304 1024 = (19013027155629/1024000000000 : Rat) := lo_bits Points.e115809304 (by decide +kernel)
  have hb : logHi 115922399 1024 = (371375262963/20000000000 : Rat) := hi_bits Points.e115922399 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19013027155629/1024000000000 : Rat) (371375262963/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b560 : blockOK 1024 115922399 116035604 = true := by
  have ha : logLo 115922399 1024 = (190137203028093/10240000000000 : Rat) := lo_bits Points.e115922399 (by decide +kernel)
  have hb : logHi 116035604 1024 = (2971110407951/160000000000 : Rat) := hi_bits Points.e116035604 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190137203028093/10240000000000 : Rat) (2971110407951/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N689
namespace N690
def base : BD := ⟨690, (13771919/524288 : Rat), (27543839/1048576 : Rat), (8366286466221/1280000000000 : Rat), (1045894113279/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1337037457649706069330195079221218659973344692174470274068195610083393874078066975399830576994895562185897634201584008103963239409743769761555383802705587298066508326251920233925700878796282169776933146578720161474841664815082247525462544555920943219895824874256524353023903818546875804666446901706470292907/269462614038919888455067363671093444964929167451091594572064804805528941029013377645169689996657568871928334874834564314592665308257525299405091724412787357892121769047031057866997691526481347091878922069309439209931647105714725791889941479308798973069119057184742788587572620843109634789516800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1486909007063/80000000000 : Rat)
theorem core_eq : coreData 690 = base := by
  unfold coreData
  simp only [show 690 < NP by decide, ite_true, C690.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b566 : blockOK 1024 116603290 116717160 = true := by
  have ha : logLo 116603290 1024 = (2377494828429/128000000000 : Rat) := lo_bits Points.e116603290 (by decide +kernel)
  have hb : logHi 116717160 1024 = (1486042573087/80000000000 : Rat) := hi_bits Points.e116717160 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (2377494828429/128000000000 : Rat) (1486042573087/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b567 : blockOK 1024 116717160 116831141 = true := by
  have ha : logLo 116717160 1024 = (190206517746123/10240000000000 : Rat) := lo_bits Points.e116717160 (by decide +kernel)
  have hb : logHi 116831141 1024 = (743075438667/40000000000 : Rat) := hi_bits Points.e116831141 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190206517746123/10240000000000 : Rat) (743075438667/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b568 : blockOK 1024 116831141 116945233 = true := by
  have ha : logLo 116831141 1024 = (190220380689729/10240000000000 : Rat) := lo_bits Points.e116831141 (by decide +kernel)
  have hb : logHi 116945233 1024 = (594482011783/32000000000 : Rat) := hi_bits Points.e116945233 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190220380689729/10240000000000 : Rat) (594482011783/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b569 : blockOK 1024 116945233 117059437 = true := by
  have ha : logLo 116945233 1024 = (47556828040383/2560000000000 : Rat) := lo_bits Points.e116945233 (by decide +kernel)
  have hb : logHi 117059437 1024 = (1486259181581/80000000000 : Rat) := hi_bits Points.e117059437 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47556828040383/2560000000000 : Rat) (1486259181581/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b570 : blockOK 1024 117059437 117173752 = true := by
  have ha : logLo 117059437 1024 = (38046848726667/2048000000000 : Rat) := lo_bits Points.e117059437 (by decide +kernel)
  have hb : logHi 117173752 1024 = (371591871457/20000000000 : Rat) := hi_bits Points.e117173752 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38046848726667/2048000000000 : Rat) (371591871457/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b571 : blockOK 1024 117173752 117288179 = true := by
  have ha : logLo 117173752 1024 = (190248106576941/10240000000000 : Rat) := lo_bits Points.e117173752 (by decide +kernel)
  have hb : logHi 117288179 1024 = (2972843275903/160000000000 : Rat) := hi_bits Points.e117288179 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190248106576941/10240000000000 : Rat) (2972843275903/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b572 : blockOK 1024 117288179 117402718 = true := by
  have ha : logLo 117288179 1024 = (23781879756093/1280000000000 : Rat) := lo_bits Points.e117288179 (by decide +kernel)
  have hb : logHi 117402718 1024 = (2973059884397/160000000000 : Rat) := hi_bits Points.e117402718 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23781879756093/1280000000000 : Rat) (2973059884397/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b573 : blockOK 1024 117402718 117517369 = true := by
  have ha : logLo 117402718 1024 = (3805378019847/204800000000 : Rat) := lo_bits Points.e117402718 (by decide +kernel)
  have hb : logHi 117517369 1024 = (743292047161/40000000000 : Rat) := hi_bits Points.e117517369 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (3805378019847/204800000000 : Rat) (743292047161/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b574 : blockOK 1024 117517369 117632132 = true := by
  have ha : logLo 117517369 1024 = (190275832464153/10240000000000 : Rat) := lo_bits Points.e117517369 (by decide +kernel)
  have hb : logHi 117632132 1024 = (1486692398569/80000000000 : Rat) := hi_bits Points.e117632132 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190275832464153/10240000000000 : Rat) (1486692398569/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b575 : blockOK 1024 117632132 117747007 = true := by
  have ha : logLo 117632132 1024 = (190289695407759/10240000000000 : Rat) := lo_bits Points.e117632132 (by decide +kernel)
  have hb : logHi 117747007 1024 = (594698620277/32000000000 : Rat) := hi_bits Points.e117747007 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190289695407759/10240000000000 : Rat) (594698620277/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b576 : blockOK 1024 117747007 117861994 = true := by
  have ha : logLo 117747007 1024 = (95148313439781/5120000000000 : Rat) := lo_bits Points.e117747007 (by decide +kernel)
  have hb : logHi 117861994 1024 = (2973709709879/160000000000 : Rat) := hi_bits Points.e117861994 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95148313439781/5120000000000 : Rat) (2973709709879/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b577 : blockOK 1024 117861994 117977093 = true := by
  have ha : logLo 117861994 1024 = (2973601403487/160000000000 : Rat) := lo_bits Points.e117861994 (by decide +kernel)
  have hb : logHi 117977093 1024 = (1486909007063/80000000000 : Rat) := hi_bits Points.e117977093 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (2973601403487/160000000000 : Rat) (1486909007063/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N690
namespace N691
def base : BD := ⟨691, (13781895/524288 : Rat), (27563791/1048576 : Rat), (33472077336687/5120000000000 : Rat), (1046110721773/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3610012856482598950106221081314185531379445677114599481679010379997082145733115024486358710384929022167609840247389758182890020207697420677666548283467049354570682455947372475709660741260992135091013961286641791471990427655219989911435635402041344279774144024797938658808150669504965857987872014532475309477/727338540237865792665826360534084259651429901205876140036315547346173821293157202940672874170665547228525310150432359146029420812523242116753587428004828376185375556294915863226935175174994573595657559179268837867432688086128420008577927977353047228088911205135379948882862035166362334529516050000000000000 : Rat)⟩
def anchor := endpoints base 0 (2976309011807/160000000000 : Rat)
theorem core_eq : coreData 691 = base := by
  unfold coreData
  simp only [show 691 < NP by decide, ite_true, C691.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b580 : blockOK 1024 118207629 118323066 = true := by
  have ha : logLo 118207629 1024 = (9516910785519/512000000000 : Rat) := lo_bits Points.e118207629 (by decide +kernel)
  have hb : logHi 118323066 1024 = (1487125615557/80000000000 : Rat) := hi_bits Points.e118323066 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (9516910785519/512000000000 : Rat) (1487125615557/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b581 : blockOK 1024 118323066 118438615 = true := by
  have ha : logLo 118323066 1024 = (190345147182183/10240000000000 : Rat) := lo_bits Points.e118323066 (by decide +kernel)
  have hb : logHi 118438615 1024 = (371808479951/20000000000 : Rat) := hi_bits Points.e118438615 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190345147182183/10240000000000 : Rat) (371808479951/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b582 : blockOK 1024 118438615 118554277 = true := by
  have ha : logLo 118438615 1024 = (190359010125789/10240000000000 : Rat) := lo_bits Points.e118438615 (by decide +kernel)
  have hb : logHi 118554277 1024 = (594915228771/32000000000 : Rat) := hi_bits Points.e118554277 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190359010125789/10240000000000 : Rat) (594915228771/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b583 : blockOK 1024 118554277 118670052 = true := by
  have ha : logLo 118554277 1024 = (23795742699699/1280000000000 : Rat) := lo_bits Points.e118554277 (by decide +kernel)
  have hb : logHi 118670052 1024 = (2974792752349/160000000000 : Rat) := hi_bits Points.e118670052 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23795742699699/1280000000000 : Rat) (2974792752349/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b584 : blockOK 1024 118670052 118785940 = true := by
  have ha : logLo 118670052 1024 = (95189902270599/5120000000000 : Rat) := lo_bits Points.e118670052 (by decide +kernel)
  have hb : logHi 118785940 1024 = (743725264149/40000000000 : Rat) := hi_bits Points.e118785940 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95189902270599/5120000000000 : Rat) (743725264149/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b585 : blockOK 1024 118785940 118901941 = true := by
  have ha : logLo 118785940 1024 = (190386736013001/10240000000000 : Rat) := lo_bits Points.e118785940 (by decide +kernel)
  have hb : logHi 118901941 1024 = (297511766509/16000000000 : Rat) := hi_bits Points.e118901941 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190386736013001/10240000000000 : Rat) (297511766509/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b586 : blockOK 1024 118901941 119018056 = true := by
  have ha : logLo 118901941 1024 = (190400598956607/10240000000000 : Rat) := lo_bits Points.e118901941 (by decide +kernel)
  have hb : logHi 119018056 1024 = (2975225969337/160000000000 : Rat) := hi_bits Points.e119018056 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190400598956607/10240000000000 : Rat) (2975225969337/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b587 : blockOK 1024 119018056 119134284 = true := by
  have ha : logLo 119018056 1024 = (19040753042841/1024000000000 : Rat) := lo_bits Points.e119018056 (by decide +kernel)
  have hb : logHi 119134284 1024 = (185958392099/10000000000 : Rat) := hi_bits Points.e119134284 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19040753042841/1024000000000 : Rat) (185958392099/10000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b588 : blockOK 1024 119134284 119250626 = true := by
  have ha : logLo 119134284 1024 = (190414461900213/10240000000000 : Rat) := lo_bits Points.e119134284 (by decide +kernel)
  have hb : logHi 119250626 1024 = (1487775441039/80000000000 : Rat) := hi_bits Points.e119250626 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190414461900213/10240000000000 : Rat) (1487775441039/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b589 : blockOK 1024 119250626 119367081 = true := by
  have ha : logLo 119250626 1024 = (190428324843819/10240000000000 : Rat) := lo_bits Points.e119250626 (by decide +kernel)
  have hb : logHi 119367081 1024 = (119026367453/6400000000 : Rat) := hi_bits Points.e119367081 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190428324843819/10240000000000 : Rat) (119026367453/6400000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b590 : blockOK 1024 119367081 119483650 = true := by
  have ha : logLo 119367081 1024 = (95217628157811/5120000000000 : Rat) := lo_bits Points.e119367081 (by decide +kernel)
  have hb : logHi 119483650 1024 = (2975875794819/160000000000 : Rat) := hi_bits Points.e119483650 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95217628157811/5120000000000 : Rat) (2975875794819/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b591 : blockOK 1024 119483650 119600333 = true := by
  have ha : logLo 119483650 1024 = (47612279814807/2560000000000 : Rat) := lo_bits Points.e119483650 (by decide +kernel)
  have hb : logHi 119600333 1024 = (1487992049533/80000000000 : Rat) := hi_bits Points.e119600333 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47612279814807/2560000000000 : Rat) (1487992049533/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b592 : blockOK 1024 119600333 119717130 = true := by
  have ha : logLo 119600333 1024 = (190456050731031/10240000000000 : Rat) := lo_bits Points.e119600333 (by decide +kernel)
  have hb : logHi 119717130 1024 = (74405017689/4000000000 : Rat) := hi_bits Points.e119717130 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190456050731031/10240000000000 : Rat) (74405017689/4000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b593 : blockOK 1024 119717130 119834041 = true := by
  have ha : logLo 119717130 1024 = (190469913674637/10240000000000 : Rat) := lo_bits Points.e119717130 (by decide +kernel)
  have hb : logHi 119834041 1024 = (2976309011807/160000000000 : Rat) := hi_bits Points.e119834041 (by decide +kernel)
  have hd := mkBD_endpoints (x := 691) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190469913674637/10240000000000 : Rat) (2976309011807/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N691
namespace N692
def base : BD := ⟨692, (27583727/1048576 : Rat), (1723983/65536 : Rat), (66964949088783/10240000000000 : Rat), (523217817257/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1848870926889588887668229983842039315485548137416068906321193724261436896212914468780259278432225799032345851638813188149907003958160215130986990783399704479565686031548510819385371202537611191282885492947328344746730746990796641323319709780780185674305315814512348494072681197137155257606992022581207045005349/372397332601787285844903096593451140941532109417408583698593560241240996502096487905624511575380760181004958797021367882767063456011899963777836763138472128606912284822996921972190809689597221680976670299785644988125536300097751044391899124404760180781522537029314533828025362005177515279112217600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2978475096747/160000000000 : Rat)
theorem core_eq : coreData 692 = base := by
  unfold coreData
  simp only [show 692 < NP by decide, ite_true, C692.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b594 : blockOK 1024 119834041 119951066 = true := by
  have ha : logLo 119834041 1024 = (4761921128661/256000000000 : Rat) := lo_bits Points.e119834041 (by decide +kernel)
  have hb : logHi 119951066 1024 = (1488208658027/80000000000 : Rat) := hi_bits Points.e119951066 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (4761921128661/256000000000 : Rat) (1488208658027/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b595 : blockOK 1024 119951066 120068205 = true := by
  have ha : logLo 119951066 1024 = (190483776618243/10240000000000 : Rat) := lo_bits Points.e119951066 (by decide +kernel)
  have hb : logHi 120068205 1024 = (744158481137/40000000000 : Rat) := hi_bits Points.e120068205 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190483776618243/10240000000000 : Rat) (744158481137/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b596 : blockOK 1024 120068205 120185459 = true := by
  have ha : logLo 120068205 1024 = (190497639561849/10240000000000 : Rat) := lo_bits Points.e120068205 (by decide +kernel)
  have hb : logHi 120185459 1024 = (595348445759/32000000000 : Rat) := hi_bits Points.e120185459 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190497639561849/10240000000000 : Rat) (595348445759/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b597 : blockOK 1024 120185459 120302827 = true := by
  have ha : logLo 120185459 1024 = (47626142758413/2560000000000 : Rat) := lo_bits Points.e120185459 (by decide +kernel)
  have hb : logHi 120302827 1024 = (2976958837289/160000000000 : Rat) := hi_bits Points.e120302827 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47626142758413/2560000000000 : Rat) (2976958837289/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b598 : blockOK 1024 120302827 120420310 = true := by
  have ha : logLo 120302827 1024 = (95259216988629/5120000000000 : Rat) := lo_bits Points.e120302827 (by decide +kernel)
  have hb : logHi 120420310 1024 = (93033348173/5000000000 : Rat) := hi_bits Points.e120420310 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95259216988629/5120000000000 : Rat) (93033348173/5000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b599 : blockOK 1024 120420310 120537907 = true := by
  have ha : logLo 120420310 1024 = (190525365449061/10240000000000 : Rat) := lo_bits Points.e120420310 (by decide +kernel)
  have hb : logHi 120537907 1024 = (297728375003/16000000000 : Rat) := hi_bits Points.e120537907 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190525365449061/10240000000000 : Rat) (297728375003/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b600 : blockOK 1024 120537907 120655619 = true := by
  have ha : logLo 120537907 1024 = (190539228392667/10240000000000 : Rat) := lo_bits Points.e120537907 (by decide +kernel)
  have hb : logHi 120655619 1024 = (2977392054277/160000000000 : Rat) := hi_bits Points.e120655619 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190539228392667/10240000000000 : Rat) (2977392054277/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b601 : blockOK 1024 120655619 120773446 = true := by
  have ha : logLo 120655619 1024 = (19054615986447/1024000000000 : Rat) := lo_bits Points.e120655619 (by decide +kernel)
  have hb : logHi 120773446 1024 = (2977608662771/160000000000 : Rat) := hi_bits Points.e120773446 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19054615986447/1024000000000 : Rat) (2977608662771/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b602 : blockOK 1024 120773446 120891388 = true := by
  have ha : logLo 120773446 1024 = (47640005702019/2560000000000 : Rat) := lo_bits Points.e120773446 (by decide +kernel)
  have hb : logHi 120891388 1024 = (1488858483509/80000000000 : Rat) := hi_bits Points.e120891388 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47640005702019/2560000000000 : Rat) (1488858483509/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b603 : blockOK 1024 120891388 121009445 = true := by
  have ha : logLo 120891388 1024 = (190566954279879/10240000000000 : Rat) := lo_bits Points.e120891388 (by decide +kernel)
  have hb : logHi 121009445 1024 = (595565054253/32000000000 : Rat) := hi_bits Points.e121009445 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190566954279879/10240000000000 : Rat) (595565054253/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b604 : blockOK 1024 121009445 121127618 = true := by
  have ha : logLo 121009445 1024 = (95286942875841/5120000000000 : Rat) := lo_bits Points.e121009445 (by decide +kernel)
  have hb : logHi 121127618 1024 = (2978041879759/160000000000 : Rat) := hi_bits Points.e121127618 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95286942875841/5120000000000 : Rat) (2978041879759/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b605 : blockOK 1024 121127618 121245906 = true := by
  have ha : logLo 121127618 1024 = (23823468586911/1280000000000 : Rat) := lo_bits Points.e121127618 (by decide +kernel)
  have hb : logHi 121245906 1024 = (1489075092003/80000000000 : Rat) := hi_bits Points.e121245906 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23823468586911/1280000000000 : Rat) (1489075092003/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b606 : blockOK 1024 121245906 121364310 = true := by
  have ha : logLo 121245906 1024 = (190594680167091/10240000000000 : Rat) := lo_bits Points.e121245906 (by decide +kernel)
  have hb : logHi 121364310 1024 = (1191346717/64000000 : Rat) := hi_bits Points.e121364310 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190594680167091/10240000000000 : Rat) (1191346717/64000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b607 : blockOK 1024 121364310 121482829 = true := by
  have ha : logLo 121364310 1024 = (190608543110697/10240000000000 : Rat) := lo_bits Points.e121364310 (by decide +kernel)
  have hb : logHi 121482829 1024 = (2978475096747/160000000000 : Rat) := hi_bits Points.e121482829 (by decide +kernel)
  have hd := mkBD_endpoints (x := 692) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190608543110697/10240000000000 : Rat) (2978475096747/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N692
namespace N693
def base : BD := ⟨693, (27603651/1048576 : Rat), (6900913/262144 : Rat), (66978812032389/10240000000000 : Rat), (16353941297/2500000000 : Rat), (0/1 : Rat), (0/1 : Rat), (231176712535082859447483789472776710879185024744969514164204847405826294706973916675469159539266900658377279593671164334853944345016603875341448736277203584860504794409921748034466351251775786305446159965292001522549948855387258463334747838463341576083820909896063853142052224958932538906715682447135109234653/46549666575223410730612887074181392617691513677176072962324195030155124562762060988203063946922595022625619849627670985345882932001487495472229595392309016075864035602874615246523851211199652710122083787473205623515692037512218880548987390550595022597690317128664316728503170250647189409889027200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2980641181687/160000000000 : Rat)
theorem core_eq : coreData 693 = base := by
  unfold coreData
  simp only [show 693 < NP by decide, ite_true, C693.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b608 : blockOK 1024 121482829 121601464 = true := by
  have ha : logLo 121482829 1024 = (76246189833/4096000000 : Rat) := lo_bits Points.e121482829 (by decide +kernel)
  have hb : logHi 121601464 1024 = (2978691705241/160000000000 : Rat) := hi_bits Points.e121601464 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (76246189833/4096000000 : Rat) (2978691705241/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b609 : blockOK 1024 121601464 121720215 = true := by
  have ha : logLo 121601464 1024 = (95314668763053/5120000000000 : Rat) := lo_bits Points.e121601464 (by decide +kernel)
  have hb : logHi 121720215 1024 = (186175000593/10000000000 : Rat) := hi_bits Points.e121720215 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95314668763053/5120000000000 : Rat) (186175000593/10000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b610 : blockOK 1024 121720215 121839082 = true := by
  have ha : logLo 121720215 1024 = (190636268997909/10240000000000 : Rat) := lo_bits Points.e121720215 (by decide +kernel)
  have hb : logHi 121839082 1024 = (1489508308991/80000000000 : Rat) := hi_bits Points.e121839082 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190636268997909/10240000000000 : Rat) (1489508308991/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b611 : blockOK 1024 121839082 121958065 = true := by
  have ha : logLo 121839082 1024 = (38130026388303/2048000000000 : Rat) := lo_bits Points.e121839082 (by decide +kernel)
  have hb : logHi 121958065 1024 = (2979124922229/160000000000 : Rat) := hi_bits Points.e121958065 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38130026388303/2048000000000 : Rat) (2979124922229/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b612 : blockOK 1024 121958065 122077164 = true := by
  have ha : logLo 121958065 1024 = (95328531706659/5120000000000 : Rat) := lo_bits Points.e121958065 (by decide +kernel)
  have hb : logHi 122077164 1024 = (744808306619/40000000000 : Rat) := hi_bits Points.e122077164 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95328531706659/5120000000000 : Rat) (744808306619/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b613 : blockOK 1024 122077164 122196379 = true := by
  have ha : logLo 122077164 1024 = (190663994885121/10240000000000 : Rat) := lo_bits Points.e122077164 (by decide +kernel)
  have hb : logHi 122196379 1024 = (297944983497/16000000000 : Rat) := hi_bits Points.e122196379 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190663994885121/10240000000000 : Rat) (297944983497/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b614 : blockOK 1024 122196379 122315711 = true := by
  have ha : logLo 122196379 1024 = (190677857828727/10240000000000 : Rat) := lo_bits Points.e122196379 (by decide +kernel)
  have hb : logHi 122315711 1024 = (2979558139217/160000000000 : Rat) := hi_bits Points.e122315711 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190677857828727/10240000000000 : Rat) (2979558139217/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b615 : blockOK 1024 122315711 122435159 = true := by
  have ha : logLo 122315711 1024 = (19068478930053/1024000000000 : Rat) := lo_bits Points.e122315711 (by decide +kernel)
  have hb : logHi 122435159 1024 = (2979774747711/160000000000 : Rat) := hi_bits Points.e122435159 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19068478930053/1024000000000 : Rat) (2979774747711/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b616 : blockOK 1024 122435159 122554724 = true := by
  have ha : logLo 122435159 1024 = (23837331530517/1280000000000 : Rat) := lo_bits Points.e122435159 (by decide +kernel)
  have hb : logHi 122554724 1024 = (1489941525979/80000000000 : Rat) := hi_bits Points.e122554724 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23837331530517/1280000000000 : Rat) (1489941525979/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b617 : blockOK 1024 122554724 122674406 = true := by
  have ha : logLo 122554724 1024 = (190705583715939/10240000000000 : Rat) := lo_bits Points.e122554724 (by decide +kernel)
  have hb : logHi 122674406 1024 = (745024915113/40000000000 : Rat) := hi_bits Points.e122674406 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190705583715939/10240000000000 : Rat) (745024915113/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b618 : blockOK 1024 122674406 122794205 = true := by
  have ha : logLo 122674406 1024 = (38143889331909/2048000000000 : Rat) := lo_bits Points.e122674406 (by decide +kernel)
  have hb : logHi 122794205 1024 = (2980207964699/160000000000 : Rat) := hi_bits Points.e122794205 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38143889331909/2048000000000 : Rat) (2980207964699/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b619 : blockOK 1024 122794205 122914121 = true := by
  have ha : logLo 122794205 1024 = (47681594532837/2560000000000 : Rat) := lo_bits Points.e122794205 (by decide +kernel)
  have hb : logHi 122914121 1024 = (2980424573193/160000000000 : Rat) := hi_bits Points.e122914121 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47681594532837/2560000000000 : Rat) (2980424573193/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b620 : blockOK 1024 122914121 123034154 = true := by
  have ha : logLo 122914121 1024 = (95370120537477/5120000000000 : Rat) := lo_bits Points.e122914121 (by decide +kernel)
  have hb : logHi 123034154 1024 = (4657082621/250000000 : Rat) := hi_bits Points.e123034154 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95370120537477/5120000000000 : Rat) (4657082621/250000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b621 : blockOK 1024 123034154 123154304 = true := by
  have ha : logLo 123034154 1024 = (190747172546757/10240000000000 : Rat) := lo_bits Points.e123034154 (by decide +kernel)
  have hb : logHi 123154304 1024 = (2980641181687/160000000000 : Rat) := hi_bits Points.e123154304 (by decide +kernel)
  have hd := mkBD_endpoints (x := 693) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190747172546757/10240000000000 : Rat) (2980641181687/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N693
namespace N694
def base : BD := ⟨694, (3452945/131072 : Rat), (27623561/1048576 : Rat), (13398534995199/2048000000000 : Rat), (523434425751/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (924977454741644982195450366610559772271184613314338825560833783030898864215842921975261253815771715828316964553722726185248478500358238399958923606433024386940794255465160558495306938417624621172212003296546468528311351578460119629480147596960837830690293735796117324020734641156867833669758650826829118191737/186198666300893642922451548296725570470766054708704291849296780120620498251048243952812255787690380090502479398510683941383531728005949981888918381569236064303456142411498460986095404844798610840488335149892822494062768150048875522195949562202380090390761268514657266914012681002588757639556108800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1491457785437/80000000000 : Rat)
theorem core_eq : coreData 694 = base := by
  unfold coreData
  simp only [show 694 < NP by decide, ite_true, C694.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b622 : blockOK 1024 123154304 123274571 = true := by
  have ha : logLo 123154304 1024 = (298053287529/16000000000 : Rat) := lo_bits Points.e123154304 (by decide +kernel)
  have hb : logHi 123274571 1024 = (2980857790181/160000000000 : Rat) := hi_bits Points.e123274571 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (298053287529/16000000000 : Rat) (2980857790181/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b623 : blockOK 1024 123274571 123394956 = true := by
  have ha : logLo 123274571 1024 = (95383983481083/5120000000000 : Rat) := lo_bits Points.e123274571 (by decide +kernel)
  have hb : logHi 123394956 1024 = (745241523607/40000000000 : Rat) := hi_bits Points.e123394956 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95383983481083/5120000000000 : Rat) (745241523607/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b624 : blockOK 1024 123394956 123515458 = true := by
  have ha : logLo 123394956 1024 = (190774898433969/10240000000000 : Rat) := lo_bits Points.e123394956 (by decide +kernel)
  have hb : logHi 123515458 1024 = (1490591351461/80000000000 : Rat) := hi_bits Points.e123515458 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190774898433969/10240000000000 : Rat) (1490591351461/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b625 : blockOK 1024 123515458 123636078 = true := by
  have ha : logLo 123515458 1024 = (7631550455103/409600000000 : Rat) := lo_bits Points.e123515458 (by decide +kernel)
  have hb : logHi 123636078 1024 = (2981291007169/160000000000 : Rat) := hi_bits Points.e123636078 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (7631550455103/409600000000 : Rat) (2981291007169/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b626 : blockOK 1024 123636078 123756816 = true := by
  have ha : logLo 123636078 1024 = (95397846424689/5120000000000 : Rat) := lo_bits Points.e123636078 (by decide +kernel)
  have hb : logHi 123756816 1024 = (2981507615663/160000000000 : Rat) := hi_bits Points.e123756816 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95397846424689/5120000000000 : Rat) (2981507615663/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b627 : blockOK 1024 123756816 123877672 = true := by
  have ha : logLo 123756816 1024 = (23851194474123/1280000000000 : Rat) := lo_bits Points.e123756816 (by decide +kernel)
  have hb : logHi 123877672 1024 = (298161591991/16000000000 : Rat) := hi_bits Points.e123877672 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23851194474123/1280000000000 : Rat) (298161591991/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b628 : blockOK 1024 123877672 123998646 = true := by
  have ha : logLo 123877672 1024 = (190816487264787/10240000000000 : Rat) := lo_bits Points.e123877672 (by decide +kernel)
  have hb : logHi 123998646 1024 = (745458132101/40000000000 : Rat) := hi_bits Points.e123998646 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190816487264787/10240000000000 : Rat) (745458132101/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b629 : blockOK 1024 123998646 124119738 = true := by
  have ha : logLo 123998646 1024 = (190830350208393/10240000000000 : Rat) := lo_bits Points.e123998646 (by decide +kernel)
  have hb : logHi 124119738 1024 = (2981940832651/160000000000 : Rat) := hi_bits Points.e124119738 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190830350208393/10240000000000 : Rat) (2981940832651/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b630 : blockOK 1024 124119738 124240948 = true := by
  have ha : logLo 124119738 1024 = (47709320420049/2560000000000 : Rat) := lo_bits Points.e124119738 (by decide +kernel)
  have hb : logHi 124240948 1024 = (1491024568449/80000000000 : Rat) := hi_bits Points.e124240948 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47709320420049/2560000000000 : Rat) (1491024568449/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b631 : blockOK 1024 124240948 124362277 = true := by
  have ha : logLo 124240948 1024 = (190844213151999/10240000000000 : Rat) := lo_bits Points.e124240948 (by decide +kernel)
  have hb : logHi 124362277 1024 = (186391609087/10000000000 : Rat) := hi_bits Points.e124362277 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190844213151999/10240000000000 : Rat) (186391609087/10000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b632 : blockOK 1024 124362277 124483724 = true := by
  have ha : logLo 124362277 1024 = (38171615219121/2048000000000 : Rat) := lo_bits Points.e124362277 (by decide +kernel)
  have hb : logHi 124483724 1024 = (2982374049639/160000000000 : Rat) := hi_bits Points.e124483724 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38171615219121/2048000000000 : Rat) (2982374049639/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b633 : blockOK 1024 124483724 124605290 = true := by
  have ha : logLo 124483724 1024 = (11929062972963/640000000000 : Rat) := lo_bits Points.e124483724 (by decide +kernel)
  have hb : logHi 124605290 1024 = (2982590658133/160000000000 : Rat) := hi_bits Points.e124605290 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (11929062972963/640000000000 : Rat) (2982590658133/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b634 : blockOK 1024 124605290 124726974 = true := by
  have ha : logLo 124605290 1024 = (95439435255507/5120000000000 : Rat) := lo_bits Points.e124605290 (by decide +kernel)
  have hb : logHi 124726974 1024 = (149134948119/8000000000 : Rat) := hi_bits Points.e124726974 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95439435255507/5120000000000 : Rat) (149134948119/8000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b635 : blockOK 1024 124726974 124848777 = true := by
  have ha : logLo 124726974 1024 = (190885801982817/10240000000000 : Rat) := lo_bits Points.e124726974 (by decide +kernel)
  have hb : logHi 124848777 1024 = (1491457785437/80000000000 : Rat) := hi_bits Points.e124848777 (by decide +kernel)
  have hd := mkBD_endpoints (x := 694) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190885801982817/10240000000000 : Rat) (1491457785437/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N694
namespace N695
def base : BD := ⟨695, (13821727/524288 : Rat), (27643455/1048576 : Rat), (67006537919601/10240000000000 : Rat), (261771364999/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (115655910078085170665262597920309338373255999044468848312097383783801642914362999762097501808173254126741389886135013742609668063689066359118073753375652789899371067712471181589918220297435340746103148408600192463451024777656324745567360405820370514405355421412431986480397646463951718576296607123054009577639/23274833287611705365306443537090696308845756838588036481162097515077562281381030494101531973461297511312809924813835492672941466000743747736114797696154508037932017801437307623261925605599826355061041893736602811757846018756109440274493695275297511298845158564332158364251585125323594704944513600000000000000 : Rat)⟩
def anchor := endpoints base 0 (1492540827907/80000000000 : Rat)
theorem core_eq : coreData 695 = base := by
  unfold coreData
  simp only [show 695 < NP by decide, ite_true, C695.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b636 : blockOK 1024 124848777 124970699 = true := by
  have ha : logLo 124848777 1024 = (190899664926423/10240000000000 : Rat) := lo_bits Points.e124848777 (by decide +kernel)
  have hb : logHi 124970699 1024 = (2983023875121/160000000000 : Rat) := hi_bits Points.e124970699 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190899664926423/10240000000000 : Rat) (2983023875121/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b637 : blockOK 1024 124970699 125092740 = true := by
  have ha : logLo 124970699 1024 = (95453298199113/5120000000000 : Rat) := lo_bits Points.e124970699 (by decide +kernel)
  have hb : logHi 125092740 1024 = (372891522421/20000000000 : Rat) := hi_bits Points.e125092740 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95453298199113/5120000000000 : Rat) (372891522421/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b638 : blockOK 1024 125092740 125214900 = true := by
  have ha : logLo 125092740 1024 = (190913527870029/10240000000000 : Rat) := lo_bits Points.e125092740 (by decide +kernel)
  have hb : logHi 125214900 1024 = (1491674393931/80000000000 : Rat) := hi_bits Points.e125214900 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190913527870029/10240000000000 : Rat) (1491674393931/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b639 : blockOK 1024 125214900 125337180 = true := by
  have ha : logLo 125214900 1024 = (38185478162727/2048000000000 : Rat) := lo_bits Points.e125214900 (by decide +kernel)
  have hb : logHi 125337180 1024 = (2983457092109/160000000000 : Rat) := hi_bits Points.e125337180 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38185478162727/2048000000000 : Rat) (2983457092109/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b640 : blockOK 1024 125337180 125459579 = true := by
  have ha : logLo 125337180 1024 = (95467161142719/5120000000000 : Rat) := lo_bits Points.e125337180 (by decide +kernel)
  have hb : logHi 125459579 1024 = (2983673700603/160000000000 : Rat) := hi_bits Points.e125459579 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95467161142719/5120000000000 : Rat) (2983673700603/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b641 : blockOK 1024 125459579 125582098 = true := by
  have ha : logLo 125459579 1024 = (47737046307261/2560000000000 : Rat) := lo_bits Points.e125459579 (by decide +kernel)
  have hb : logHi 125582098 1024 = (59675640097/3200000000 : Rat) := hi_bits Points.e125582098 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47737046307261/2560000000000 : Rat) (59675640097/3200000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b642 : blockOK 1024 125582098 125704736 = true := by
  have ha : logLo 125582098 1024 = (190955116700847/10240000000000 : Rat) := lo_bits Points.e125582098 (by decide +kernel)
  have hb : logHi 125704736 1024 = (93249956667/5000000000 : Rat) := hi_bits Points.e125704736 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190955116700847/10240000000000 : Rat) (93249956667/5000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b643 : blockOK 1024 125704736 125827494 = true := by
  have ha : logLo 125704736 1024 = (190968979644453/10240000000000 : Rat) := lo_bits Points.e125704736 (by decide +kernel)
  have hb : logHi 125827494 1024 = (2984106917591/160000000000 : Rat) := hi_bits Points.e125827494 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (190968979644453/10240000000000 : Rat) (2984106917591/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b644 : blockOK 1024 125827494 125950372 = true := by
  have ha : logLo 125827494 1024 = (5967997222383/320000000000 : Rat) := lo_bits Points.e125827494 (by decide +kernel)
  have hb : logHi 125950372 1024 = (596864705217/32000000000 : Rat) := hi_bits Points.e125950372 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (5967997222383/320000000000 : Rat) (596864705217/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b645 : blockOK 1024 125950372 126073370 = true := by
  have ha : logLo 125950372 1024 = (95494887029931/5120000000000 : Rat) := lo_bits Points.e125950372 (by decide +kernel)
  have hb : logHi 126073370 1024 = (746107957583/40000000000 : Rat) := hi_bits Points.e126073370 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95494887029931/5120000000000 : Rat) (746107957583/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b646 : blockOK 1024 126073370 126196488 = true := by
  have ha : logLo 126073370 1024 = (38199341106333/2048000000000 : Rat) := lo_bits Points.e126073370 (by decide +kernel)
  have hb : logHi 126196488 1024 = (2984540134579/160000000000 : Rat) := hi_bits Points.e126196488 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38199341106333/2048000000000 : Rat) (2984540134579/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b647 : blockOK 1024 126196488 126319726 = true := by
  have ha : logLo 126196488 1024 = (47750909250867/2560000000000 : Rat) := lo_bits Points.e126196488 (by decide +kernel)
  have hb : logHi 126319726 1024 = (2984756743073/160000000000 : Rat) := hi_bits Points.e126319726 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47750909250867/2560000000000 : Rat) (2984756743073/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b648 : blockOK 1024 126319726 126443085 = true := by
  have ha : logLo 126319726 1024 = (95508749973537/5120000000000 : Rat) := lo_bits Points.e126319726 (by decide +kernel)
  have hb : logHi 126443085 1024 = (74621626183/4000000000 : Rat) := hi_bits Points.e126443085 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95508749973537/5120000000000 : Rat) (74621626183/4000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b649 : blockOK 1024 126443085 126566564 = true := by
  have ha : logLo 126443085 1024 = (191024431418877/10240000000000 : Rat) := lo_bits Points.e126443085 (by decide +kernel)
  have hb : logHi 126566564 1024 = (1492540827907/80000000000 : Rat) := hi_bits Points.e126566564 (by decide +kernel)
  have hd := mkBD_endpoints (x := 695) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191024431418877/10240000000000 : Rat) (1492540827907/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N695
namespace N696
def base : BD := ⟨696, (13831667/524288 : Rat), (27663335/1048576 : Rat), (67020400863207/10240000000000 : Rat), (104730206849/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3702065324583939541115388129000640004335658550197370392478760127887531364608744652320074195165178247727082081227228625547454395338929887723111995141797356891632730227987690297035331002561204034500872873654200523189237457080959816941665662531216658998209703640596196935584091883426878356331067629508857347576323/744794665203574571689806193186902281883064218834817167397187120482481993004192975811249023150761520362009917594042735765534126912023799927555673526276944257213824569645993843944381619379194443361953340599571289976251072600195502088783798248809520361563045074058629067656050724010355030558224435200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2987139436507/160000000000 : Rat)
theorem core_eq : coreData 696 = base := by
  unfold coreData
  simp only [show 696 < NP by decide, ite_true, C696.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b650 : blockOK 1024 126566564 126690164 = true := by
  have ha : logLo 126566564 1024 = (191038294362483/10240000000000 : Rat) := lo_bits Points.e126566564 (by decide +kernel)
  have hb : logHi 126690164 1024 = (2985189960061/160000000000 : Rat) := hi_bits Points.e126690164 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191038294362483/10240000000000 : Rat) (2985189960061/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b651 : blockOK 1024 126690164 126813884 = true := by
  have ha : logLo 126690164 1024 = (95522612917143/5120000000000 : Rat) := lo_bits Points.e126690164 (by decide +kernel)
  have hb : logHi 126813884 1024 = (597081313711/32000000000 : Rat) := hi_bits Points.e126813884 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95522612917143/5120000000000 : Rat) (597081313711/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b652 : blockOK 1024 126813884 126937725 = true := by
  have ha : logLo 126813884 1024 = (47764772194473/2560000000000 : Rat) := lo_bits Points.e126813884 (by decide +kernel)
  have hb : logHi 126937725 1024 = (1492757436401/80000000000 : Rat) := hi_bits Points.e126937725 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47764772194473/2560000000000 : Rat) (1492757436401/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b653 : blockOK 1024 126937725 127061687 = true := by
  have ha : logLo 126937725 1024 = (38213204049939/2048000000000 : Rat) := lo_bits Points.e126937725 (by decide +kernel)
  have hb : logHi 127061687 1024 = (186608217581/10000000000 : Rat) := hi_bits Points.e127061687 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38213204049939/2048000000000 : Rat) (186608217581/10000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b654 : blockOK 1024 127061687 127185770 = true := by
  have ha : logLo 127061687 1024 = (191079883193301/10240000000000 : Rat) := lo_bits Points.e127061687 (by decide +kernel)
  have hb : logHi 127185770 1024 = (2985839785543/160000000000 : Rat) := hi_bits Points.e127185770 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191079883193301/10240000000000 : Rat) (2985839785543/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b655 : blockOK 1024 127185770 127309974 = true := by
  have ha : logLo 127185770 1024 = (11942925916569/640000000000 : Rat) := lo_bits Points.e127185770 (by decide +kernel)
  have hb : logHi 127309974 1024 = (298594808979/16000000000 : Rat) := hi_bits Points.e127309974 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (11942925916569/640000000000 : Rat) (298594808979/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b656 : blockOK 1024 127309974 127434300 = true := by
  have ha : logLo 127309974 1024 = (191093746136907/10240000000000 : Rat) := lo_bits Points.e127309974 (by decide +kernel)
  have hb : logHi 127434300 1024 = (746541174571/40000000000 : Rat) := hi_bits Points.e127434300 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191093746136907/10240000000000 : Rat) (746541174571/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b657 : blockOK 1024 127434300 127558747 = true := by
  have ha : logLo 127434300 1024 = (191107609080513/10240000000000 : Rat) := lo_bits Points.e127434300 (by decide +kernel)
  have hb : logHi 127558747 1024 = (2986273002531/160000000000 : Rat) := hi_bits Points.e127558747 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191107609080513/10240000000000 : Rat) (2986273002531/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b658 : blockOK 1024 127558747 127683316 = true := by
  have ha : logLo 127558747 1024 = (47778635138079/2560000000000 : Rat) := lo_bits Points.e127558747 (by decide +kernel)
  have hb : logHi 127683316 1024 = (119459584441/6400000000 : Rat) := hi_bits Points.e127683316 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47778635138079/2560000000000 : Rat) (119459584441/6400000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b659 : blockOK 1024 127683316 127808006 = true := by
  have ha : logLo 127683316 1024 = (95564201747961/5120000000000 : Rat) := lo_bits Points.e127683316 (by decide +kernel)
  have hb : logHi 127808006 1024 = (373324739409/20000000000 : Rat) := hi_bits Points.e127808006 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95564201747961/5120000000000 : Rat) (373324739409/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b660 : blockOK 1024 127808006 127932818 = true := by
  have ha : logLo 127808006 1024 = (7645413398709/409600000000 : Rat) := lo_bits Points.e127808006 (by decide +kernel)
  have hb : logHi 127932818 1024 = (1493407261883/80000000000 : Rat) := hi_bits Points.e127932818 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (7645413398709/409600000000 : Rat) (1493407261883/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b661 : blockOK 1024 127932818 128057752 = true := by
  have ha : logLo 127932818 1024 = (191149197911331/10240000000000 : Rat) := lo_bits Points.e127932818 (by decide +kernel)
  have hb : logHi 128057752 1024 = (2986922828013/160000000000 : Rat) := hi_bits Points.e128057752 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191149197911331/10240000000000 : Rat) (2986922828013/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b662 : blockOK 1024 128057752 128182808 = true := by
  have ha : logLo 128057752 1024 = (95578064691567/5120000000000 : Rat) := lo_bits Points.e128057752 (by decide +kernel)
  have hb : logHi 128182808 1024 = (2987139436507/160000000000 : Rat) := hi_bits Points.e128182808 (by decide +kernel)
  have hd := mkBD_endpoints (x := 696) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95578064691567/5120000000000 : Rat) (2987139436507/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N696
namespace N697
def base : BD := ⟨697, (216275/8192 : Rat), (27683201/1048576 : Rat), (67034263806813/10240000000000 : Rat), (130939834623/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (231446152410709258037767225414384074660511413479712374450267959349685717460539763389570914585379747942734015961321694864277035560916926818847375982990262082656989592129977207219637691548622133951926203328495233849737065028839616467125224786406792421550645883742594938576848300248558863959470014155273337053403/46549666575223410730612887074181392617691513677176072962324195030155124562762060988203063946922595022625619849627670985345882932001487495472229595392309016075864035602874615246523851211199652710122083787473205623515692037512218880548987390550595022597690317128664316728503170250647189409889027200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2989305521447/160000000000 : Rat)
theorem core_eq : coreData 697 = base := by
  unfold coreData
  simp only [show 697 < NP by decide, ite_true, C697.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b663 : blockOK 1024 128182808 128307986 = true := by
  have ha : logLo 128182808 1024 = (9558499616337/512000000000 : Rat) := lo_bits Points.e128182808 (by decide +kernel)
  have hb : logHi 128307986 1024 = (1493623870377/80000000000 : Rat) := hi_bits Points.e128307986 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (9558499616337/512000000000 : Rat) (1493623870377/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b664 : blockOK 1024 128307986 128433286 = true := by
  have ha : logLo 128307986 1024 = (191176923798543/10240000000000 : Rat) := lo_bits Points.e128307986 (by decide +kernel)
  have hb : logHi 128433286 1024 = (2987356045001/160000000000 : Rat) := hi_bits Points.e128433286 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191176923798543/10240000000000 : Rat) (2987356045001/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b665 : blockOK 1024 128433286 128558709 = true := by
  have ha : logLo 128433286 1024 = (95591927635173/5120000000000 : Rat) := lo_bits Points.e128433286 (by decide +kernel)
  have hb : logHi 128558709 1024 = (597514530699/32000000000 : Rat) := hi_bits Points.e128558709 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95591927635173/5120000000000 : Rat) (597514530699/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b666 : blockOK 1024 128558709 128684254 = true := by
  have ha : logLo 128558709 1024 = (2987464347093/160000000000 : Rat) := lo_bits Points.e128558709 (by decide +kernel)
  have hb : logHi 128684254 1024 = (1493840478871/80000000000 : Rat) := hi_bits Points.e128684254 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (2987464347093/160000000000 : Rat) (1493840478871/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b667 : blockOK 1024 128684254 128809922 = true := by
  have ha : logLo 128684254 1024 = (38240929937151/2048000000000 : Rat) := lo_bits Points.e128684254 (by decide +kernel)
  have hb : logHi 128809922 1024 = (746974391559/40000000000 : Rat) := hi_bits Points.e128809922 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38240929937151/2048000000000 : Rat) (746974391559/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b668 : blockOK 1024 128809922 128935712 = true := by
  have ha : logLo 128809922 1024 = (191218512629361/10240000000000 : Rat) := lo_bits Points.e128809922 (by decide +kernel)
  have hb : logHi 128935712 1024 = (2988005870483/160000000000 : Rat) := hi_bits Points.e128935712 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191218512629361/10240000000000 : Rat) (2988005870483/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b669 : blockOK 1024 128935712 129061625 = true := by
  have ha : logLo 128935712 1024 = (47806361025291/2560000000000 : Rat) := lo_bits Points.e128935712 (by decide +kernel)
  have hb : logHi 129061625 1024 = (2988222478977/160000000000 : Rat) := hi_bits Points.e129061625 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47806361025291/2560000000000 : Rat) (2988222478977/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b670 : blockOK 1024 129061625 129187661 = true := by
  have ha : logLo 129061625 1024 = (19123930704477/1024000000000 : Rat) := lo_bits Points.e129061625 (by decide +kernel)
  have hb : logHi 129187661 1024 = (373541347903/20000000000 : Rat) := hi_bits Points.e129187661 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19123930704477/1024000000000 : Rat) (373541347903/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b671 : blockOK 1024 129187661 129313820 = true := by
  have ha : logLo 129187661 1024 = (191246238516573/10240000000000 : Rat) := lo_bits Points.e129187661 (by decide +kernel)
  have hb : logHi 129313820 1024 = (1494273695859/80000000000 : Rat) := hi_bits Points.e129313820 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191246238516573/10240000000000 : Rat) (1494273695859/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b672 : blockOK 1024 129313820 129440103 = true := by
  have ha : logLo 129313820 1024 = (191260101460179/10240000000000 : Rat) := lo_bits Points.e129313820 (by decide +kernel)
  have hb : logHi 129440103 1024 = (597731139193/32000000000 : Rat) := hi_bits Points.e129440103 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191260101460179/10240000000000 : Rat) (597731139193/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b673 : blockOK 1024 129440103 129566509 = true := by
  have ha : logLo 129440103 1024 = (95633516465991/5120000000000 : Rat) := lo_bits Points.e129440103 (by decide +kernel)
  have hb : logHi 129566509 1024 = (747191000053/40000000000 : Rat) := hi_bits Points.e129566509 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95633516465991/5120000000000 : Rat) (747191000053/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b674 : blockOK 1024 129566509 129693038 = true := by
  have ha : logLo 129566509 1024 = (38254792880757/2048000000000 : Rat) := lo_bits Points.e129566509 (by decide +kernel)
  have hb : logHi 129693038 1024 = (1494490304353/80000000000 : Rat) := hi_bits Points.e129693038 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38254792880757/2048000000000 : Rat) (1494490304353/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b675 : blockOK 1024 129693038 129819691 = true := by
  have ha : logLo 129693038 1024 = (191287827347391/10240000000000 : Rat) := lo_bits Points.e129693038 (by decide +kernel)
  have hb : logHi 129819691 1024 = (2989088912953/160000000000 : Rat) := hi_bits Points.e129819691 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191287827347391/10240000000000 : Rat) (2989088912953/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b676 : blockOK 1024 129819691 129946468 = true := by
  have ha : logLo 129819691 1024 = (95647379409597/5120000000000 : Rat) := lo_bits Points.e129819691 (by decide +kernel)
  have hb : logHi 129946468 1024 = (2989305521447/160000000000 : Rat) := hi_bits Points.e129946468 (by decide +kernel)
  have hd := mkBD_endpoints (x := 697) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95647379409597/5120000000000 : Rat) (2989305521447/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N697
namespace N698
def base : BD := ⟨698, (6925763/262144 : Rat), (27703053/1048576 : Rat), (67048126750419/10240000000000 : Rat), (523867642739/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (926052119433394473731393287198415815977947068522254658514885213583692124810957236613974942362946216940075345081363882117409291545414016444228483275760689503941660323849419478184172168523592431107147034016989302165052374023958013284871673536636928190369502885795087551164576123882073626699712079362840901047987/186198666300893642922451548296725570470766054708704291849296780120620498251048243952812255787690380090502479398510683941383531728005949981888918381569236064303456142411498460986095404844798610840488335149892822494062768150048875522195949562202380090390761268514657266914012681002588757639556108800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2991471606387/160000000000 : Rat)
theorem core_eq : coreData 698 = base := by
  unfold coreData
  simp only [show 698 < NP by decide, ite_true, C698.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b677 : blockOK 1024 129946468 130073368 = true := by
  have ha : logLo 129946468 1024 = (478271554407/25600000000 : Rat) := lo_bits Points.e129946468 (by decide +kernel)
  have hb : logHi 130073368 1024 = (1494706912847/80000000000 : Rat) := hi_bits Points.e130073368 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (478271554407/25600000000 : Rat) (1494706912847/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b678 : blockOK 1024 130073368 130200392 = true := by
  have ha : logLo 130073368 1024 = (191315553234603/10240000000000 : Rat) := lo_bits Points.e130073368 (by decide +kernel)
  have hb : logHi 130200392 1024 = (747407608547/40000000000 : Rat) := hi_bits Points.e130200392 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191315553234603/10240000000000 : Rat) (747407608547/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b679 : blockOK 1024 130200392 130327540 = true := by
  have ha : logLo 130200392 1024 = (191329416178209/10240000000000 : Rat) := lo_bits Points.e130200392 (by decide +kernel)
  have hb : logHi 130327540 1024 = (597947747687/32000000000 : Rat) := hi_bits Points.e130327540 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191329416178209/10240000000000 : Rat) (597947747687/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b680 : blockOK 1024 130327540 130454812 = true := by
  have ha : logLo 130327540 1024 = (47834086912503/2560000000000 : Rat) := lo_bits Points.e130327540 (by decide +kernel)
  have hb : logHi 130454812 1024 = (1494923521341/80000000000 : Rat) := hi_bits Points.e130454812 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47834086912503/2560000000000 : Rat) (1494923521341/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b681 : blockOK 1024 130454812 130582209 = true := by
  have ha : logLo 130454812 1024 = (38268655824363/2048000000000 : Rat) := lo_bits Points.e130454812 (by decide +kernel)
  have hb : logHi 130582209 1024 = (373757956397/20000000000 : Rat) := hi_bits Points.e130582209 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (38268655824363/2048000000000 : Rat) (373757956397/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b682 : blockOK 1024 130582209 130709730 = true := by
  have ha : logLo 130582209 1024 = (191357142065421/10240000000000 : Rat) := lo_bits Points.e130582209 (by decide +kernel)
  have hb : logHi 130709730 1024 = (2990171955423/160000000000 : Rat) := hi_bits Points.e130709730 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191357142065421/10240000000000 : Rat) (2990171955423/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b683 : blockOK 1024 130709730 130837376 = true := by
  have ha : logLo 130709730 1024 = (23920509192153/1280000000000 : Rat) := lo_bits Points.e130709730 (by decide +kernel)
  have hb : logHi 130837376 1024 = (2990388563917/160000000000 : Rat) := hi_bits Points.e130837376 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23920509192153/1280000000000 : Rat) (2990388563917/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b684 : blockOK 1024 130837376 130965146 = true := by
  have ha : logLo 130837376 1024 = (19137793648083/1024000000000 : Rat) := lo_bits Points.e130837376 (by decide +kernel)
  have hb : logHi 130965146 1024 = (747624217041/40000000000 : Rat) := hi_bits Points.e130965146 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19137793648083/1024000000000 : Rat) (747624217041/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b685 : blockOK 1024 130965146 131093041 = true := by
  have ha : logLo 130965146 1024 = (191384867952633/10240000000000 : Rat) := lo_bits Points.e130965146 (by decide +kernel)
  have hb : logHi 131093041 1024 = (1495356738329/80000000000 : Rat) := hi_bits Points.e131093041 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191384867952633/10240000000000 : Rat) (1495356738329/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b686 : blockOK 1024 131093041 131221061 = true := by
  have ha : logLo 131093041 1024 = (191398730896239/10240000000000 : Rat) := lo_bits Points.e131093041 (by decide +kernel)
  have hb : logHi 131221061 1024 = (598164356181/32000000000 : Rat) := hi_bits Points.e131221061 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191398730896239/10240000000000 : Rat) (598164356181/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b687 : blockOK 1024 131221061 131349206 = true := by
  have ha : logLo 131221061 1024 = (95702831184021/5120000000000 : Rat) := lo_bits Points.e131221061 (by decide +kernel)
  have hb : logHi 131349206 1024 = (2991038389399/160000000000 : Rat) := hi_bits Points.e131349206 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95702831184021/5120000000000 : Rat) (2991038389399/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b688 : blockOK 1024 131349206 131477476 = true := by
  have ha : logLo 131349206 1024 = (5981860165989/320000000000 : Rat) := lo_bits Points.e131349206 (by decide +kernel)
  have hb : logHi 131477476 1024 = (1495573346823/80000000000 : Rat) := hi_bits Points.e131477476 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (5981860165989/320000000000 : Rat) (1495573346823/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b689 : blockOK 1024 131477476 131605871 = true := by
  have ha : logLo 131477476 1024 = (191426456783451/10240000000000 : Rat) := lo_bits Points.e131477476 (by decide +kernel)
  have hb : logHi 131605871 1024 = (2991254997893/160000000000 : Rat) := hi_bits Points.e131605871 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191426456783451/10240000000000 : Rat) (2991254997893/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b690 : blockOK 1024 131605871 131734392 = true := by
  have ha : logLo 131605871 1024 = (95716694127627/5120000000000 : Rat) := lo_bits Points.e131605871 (by decide +kernel)
  have hb : logHi 131734392 1024 = (2991471606387/160000000000 : Rat) := hi_bits Points.e131734392 (by decide +kernel)
  have hd := mkBD_endpoints (x := 698) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95716694127627/5120000000000 : Rat) (2991471606387/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N698
namespace N699
def base : BD := ⟨699, (27722889/1048576 : Rat), (13861445/524288 : Rat), (2682479587761/409600000000 : Rat), (261987973493/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (57894928988551616051478004691853154412706391888021227049305497809004866412384785585030875328561711515021704688252780235541755709367093614556194421708250345230228078436642805598779905509779732150179453201705324914998764023340534320040748350558209449434247613080792876669661588684405639319903045719386966573507/11637416643805852682653221768545348154422878419294018240581048757538781140690515247050765986730648755656404962406917746336470733000371873868057398848077254018966008900718653811630962802799913177530520946868301405878923009378054720137246847637648755649422579282166079182125792562661797352472256800000000000000 : Rat)⟩
def anchor := endpoints base 0 (74838234677/4000000000 : Rat)
theorem core_eq : coreData 699 = base := by
  unfold coreData
  simp only [show 699 < NP by decide, ite_true, C699.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b691 : blockOK 1024 131734392 131863038 = true := by
  have ha : logLo 131734392 1024 = (9572362559943/512000000000 : Rat) := lo_bits Points.e131734392 (by decide +kernel)
  have hb : logHi 131863038 1024 = (1495789955317/80000000000 : Rat) := hi_bits Points.e131863038 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (9572362559943/512000000000 : Rat) (1495789955317/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b692 : blockOK 1024 131863038 131991810 = true := by
  have ha : logLo 131863038 1024 = (191454182670663/10240000000000 : Rat) := lo_bits Points.e131863038 (by decide +kernel)
  have hb : logHi 131991810 1024 = (373974564891/20000000000 : Rat) := hi_bits Points.e131991810 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191454182670663/10240000000000 : Rat) (373974564891/20000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b693 : blockOK 1024 131991810 132120708 = true := by
  have ha : logLo 131991810 1024 = (191468045614269/10240000000000 : Rat) := lo_bits Points.e131991810 (by decide +kernel)
  have hb : logHi 132120708 1024 = (23935238587/1280000000 : Rat) := hi_bits Points.e132120708 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191468045614269/10240000000000 : Rat) (23935238587/1280000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b694 : blockOK 1024 132120708 132249732 = true := by
  have ha : logLo 132120708 1024 = (23934372135759/1280000000000 : Rat) := lo_bits Points.e132120708 (by decide +kernel)
  have hb : logHi 132249732 1024 = (2992121431869/160000000000 : Rat) := hi_bits Points.e132249732 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (23934372135759/1280000000000 : Rat) (2992121431869/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b695 : blockOK 1024 132249732 132378882 = true := by
  have ha : logLo 132249732 1024 = (95744420014839/5120000000000 : Rat) := lo_bits Points.e132249732 (by decide +kernel)
  have hb : logHi 132378882 1024 = (748057434029/40000000000 : Rat) := hi_bits Points.e132378882 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95744420014839/5120000000000 : Rat) (748057434029/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b696 : blockOK 1024 132378882 132508158 = true := by
  have ha : logLo 132378882 1024 = (191495771501481/10240000000000 : Rat) := lo_bits Points.e132378882 (by decide +kernel)
  have hb : logHi 132508158 1024 = (299244634461/16000000000 : Rat) := hi_bits Points.e132508158 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191495771501481/10240000000000 : Rat) (299244634461/16000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b697 : blockOK 1024 132508158 132637560 = true := by
  have ha : logLo 132508158 1024 = (191509634445087/10240000000000 : Rat) := lo_bits Points.e132508158 (by decide +kernel)
  have hb : logHi 132637560 1024 = (2992554648857/160000000000 : Rat) := hi_bits Points.e132637560 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191509634445087/10240000000000 : Rat) (2992554648857/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b698 : blockOK 1024 132637560 132767088 = true := by
  have ha : logLo 132637560 1024 = (19151656591689/1024000000000 : Rat) := lo_bits Points.e132637560 (by decide +kernel)
  have hb : logHi 132767088 1024 = (187041434569/10000000000 : Rat) := hi_bits Points.e132767088 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (19151656591689/1024000000000 : Rat) (187041434569/10000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b699 : blockOK 1024 132767088 132896743 = true := by
  have ha : logLo 132767088 1024 = (191523497388693/10240000000000 : Rat) := lo_bits Points.e132767088 (by decide +kernel)
  have hb : logHi 132896743 1024 = (1496439780799/80000000000 : Rat) := hi_bits Points.e132896743 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191523497388693/10240000000000 : Rat) (1496439780799/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b700 : blockOK 1024 132896743 133026524 = true := by
  have ha : logLo 132896743 1024 = (191537360332299/10240000000000 : Rat) := lo_bits Points.e132896743 (by decide +kernel)
  have hb : logHi 133026524 1024 = (598597573169/32000000000 : Rat) := hi_bits Points.e133026524 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191537360332299/10240000000000 : Rat) (598597573169/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b701 : blockOK 1024 133026524 133156432 = true := by
  have ha : logLo 133026524 1024 = (95772145902051/5120000000000 : Rat) := lo_bits Points.e133026524 (by decide +kernel)
  have hb : logHi 133156432 1024 = (2993204474339/160000000000 : Rat) := hi_bits Points.e133156432 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95772145902051/5120000000000 : Rat) (2993204474339/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b702 : blockOK 1024 133156432 133286467 = true := by
  have ha : logLo 133156432 1024 = (47889538686927/2560000000000 : Rat) := lo_bits Points.e133156432 (by decide +kernel)
  have hb : logHi 133286467 1024 = (1496656389293/80000000000 : Rat) := hi_bits Points.e133286467 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47889538686927/2560000000000 : Rat) (1496656389293/80000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b703 : blockOK 1024 133286467 133416629 = true := by
  have ha : logLo 133286467 1024 = (191565086219511/10240000000000 : Rat) := lo_bits Points.e133286467 (by decide +kernel)
  have hb : logHi 133416629 1024 = (74838234677/4000000000 : Rat) := hi_bits Points.e133416629 (by decide +kernel)
  have hd := mkBD_endpoints (x := 699) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191565086219511/10240000000000 : Rat) (74838234677/4000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N699
namespace N700
def base : BD := ⟨700, (27742713/1048576 : Rat), (13871357/524288 : Rat), (33541392054717/5120000000000 : Rat), (1048276806713/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1853169692146894871928421412808220338145170056922071585701358559744010710840499236598331741656948296410951141714417710258989446309783332835204215709397664138167036435496947085317019293752244376635501084205389070821387990301023938279517231362038437394478107414589154156097475089208851282489120843588527769670599/372397332601787285844903096593451140941532109417408583698593560241240996502096487905624511575380760181004958797021367882767063456011899963777836763138472128606912284822996921972190809689597221680976670299785644988125536300097751044391899124404760180781522537029314533828025362005177515279112217600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2994504125303/160000000000 : Rat)
theorem core_eq : coreData 700 = base := by
  unfold coreData
  simp only [show 700 < NP by decide, ite_true, C700.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive : unifOK anchor = true := by
  unfold unifOK
  rw [small_primes]
  decide +kernel
theorem slope_nn : 0 ≤ slope anchor := by decide +kernel
theorem b704 : blockOK 1024 133416629 133546918 = true := by
  have ha : logLo 133416629 1024 = (191578949163117/10240000000000 : Rat) := lo_bits Points.e133416629 (by decide +kernel)
  have hb : logHi 133546918 1024 = (2993637691327/160000000000 : Rat) := hi_bits Points.e133546918 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191578949163117/10240000000000 : Rat) (2993637691327/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b705 : blockOK 1024 133546918 133677334 = true := by
  have ha : logLo 133546918 1024 = (4789647015873/256000000000 : Rat) := lo_bits Points.e133546918 (by decide +kernel)
  have hb : logHi 133677334 1024 = (2993854299821/160000000000 : Rat) := hi_bits Points.e133677334 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (4789647015873/256000000000 : Rat) (2993854299821/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b706 : blockOK 1024 133677334 133807878 = true := by
  have ha : logLo 133677334 1024 = (95799871789263/5120000000000 : Rat) := lo_bits Points.e133677334 (by decide +kernel)
  have hb : logHi 133807878 1024 = (748490651017/40000000000 : Rat) := hi_bits Points.e133807878 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95799871789263/5120000000000 : Rat) (748490651017/40000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b707 : blockOK 1024 133807878 133938549 = true := by
  have ha : logLo 133807878 1024 = (191606675050329/10240000000000 : Rat) := lo_bits Points.e133807878 (by decide +kernel)
  have hb : logHi 133938549 1024 = (598814181663/32000000000 : Rat) := hi_bits Points.e133938549 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191606675050329/10240000000000 : Rat) (598814181663/32000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b708 : blockOK 1024 133938549 134069348 = true := by
  have ha : logLo 133938549 1024 = (47903401630533/2560000000000 : Rat) := lo_bits Points.e133938549 (by decide +kernel)
  have hb : logHi 134069348 1024 = (2994287516809/160000000000 : Rat) := hi_bits Points.e134069348 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (47903401630533/2560000000000 : Rat) (2994287516809/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b709 : blockOK 1024 134069348 134200275 = true := by
  have ha : logLo 134069348 1024 = (95813734732869/5120000000000 : Rat) := lo_bits Points.e134069348 (by decide +kernel)
  have hb : logHi 134200275 1024 = (2924214669/156250000 : Rat) := hi_bits Points.e134200275 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (95813734732869/5120000000000 : Rat) (2924214669/156250000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
theorem b710 : blockOK 1024 134200275 134217728 = true := by
  have ha : logLo 134200275 1024 = (191634400937541/10240000000000 : Rat) := lo_bits Points.e134200275 (by decide +kernel)
  have hb : logHi 134217728 1024 = (2994504125303/160000000000 : Rat) := hi_bits Points.e134217728 (by decide +kernel)
  have hd := mkBD_endpoints (x := 700) ha hb (by decide +kernel)
  rw [core_eq] at hd
  apply via_uniform (d := endpoints anchor (191634400937541/10240000000000 : Rat) (2994504125303/160000000000 : Rat)) hd (by decide +kernel) (by decide +kernel) (by decide)
  · exact move_side anchor _ _ side (by decide +kernel)
  · exact move_uniform anchor _ _ positive slope_nn (by decide +kernel)
end N700
end W03Uniform.Families
