import BudgetBridge
import WeightData
import RemainderBits
import Ces649
import Ces650
import Ces651
import Ces652
import Ces653
import Ces654
import Ces655
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N649
def base : BD := ⟨649, (26712975/1048576 : Rat), (1669561/65536 : Rat), (33153229633749/5120000000000 : Rat), (1036146731049/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1864628922659937075653811676199903588741217606396197019407391139258880903130990621777867506155069073333385572018509924261635388849984017532168245428550877277111783240850027451289210243497615911177966513386988023332023115920220273240890478337606100820407676819703590643121438059791399013899/380525740349083338398836445961194116747891020567187664029825442726118031440916268564716822304918518896267992749338552216633947822051116615294743849575171534356299313250290012313972595830175855918355578865298993560562710355476264607916326246620845143493297601364061815650737600000000000000 : Rat)⟩
def anchor := endpoints base 0 (576936723769/32000000000 : Rat)
theorem core_eq : coreData 649 = base := by
  unfold coreData
  simp only [show 649 < NP by decide, ite_true, C649.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99007153704 + excess anchor 99007153704 ≤ 1508828558193 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1508828558193+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b0 : blockOK 1024 67108864 67174400 = true := by
  have ha : logLo 67108864 1024 = (90109133439/5000000000 : Rat) := lo_bits CapPoints.e67108864 (by decide +kernel)
  have hb : logHi 67174400 1024 = (1441854440311/80000000000 : Rat) := hi_bits CapPoints.e67174400 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b1 : blockOK 1024 67174400 67240000 = true := by
  have ha : logLo 67174400 1024 = (1476403494039/81920000000 : Rat) := lo_bits CapPoints.e67174400 (by decide +kernel)
  have hb : logHi 67240000 1024 = (2883817184869/160000000000 : Rat) := hi_bits CapPoints.e67240000 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b2 : blockOK 1024 67240000 67305664 = true := by
  have ha : logLo 67240000 1024 = (92278684113339/5120000000000 : Rat) := lo_bits CapPoints.e67240000 (by decide +kernel)
  have hb : logHi 67305664 1024 = (2884033793363/160000000000 : Rat) := hi_bits CapPoints.e67305664 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b3 : blockOK 1024 67305664 67371392 = true := by
  have ha : logLo 67305664 1024 = (46142807792571/2560000000000 : Rat) := lo_bits CapPoints.e67305664 (by decide +kernel)
  have hb : logHi 67371392 1024 = (288414209761/16000000000 : Rat) := hi_bits CapPoints.e67371392 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b4 : blockOK 1024 67371392 67437184 = true := by
  have ha : logLo 67371392 1024 = (184578162642087/10240000000000 : Rat) := lo_bits CapPoints.e67371392 (by decide +kernel)
  have hb : logHi 67437184 1024 = (360544838263/20000000000 : Rat) := hi_bits CapPoints.e67437184 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b5 : blockOK 1024 67437184 67503040 = true := by
  have ha : logLo 67437184 1024 = (184592025585693/10240000000000 : Rat) := lo_bits CapPoints.e67437184 (by decide +kernel)
  have hb : logHi 67503040 1024 = (2884467010351/160000000000 : Rat) := hi_bits CapPoints.e67503040 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b6 : blockOK 1024 67503040 67568960 = true := by
  have ha : logLo 67503040 1024 = (23074869632187/1280000000000 : Rat) := lo_bits CapPoints.e67503040 (by decide +kernel)
  have hb : logHi 67568960 1024 = (576936723769/32000000000 : Rat) := hi_bits CapPoints.e67568960 (by decide +kernel)
  have hd := mkBD_endpoints (x := 649) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99007153704) (cap := 1508828558193) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N649
namespace N650
def base : BD := ⟨650, (26733547/1048576 : Rat), (6683387/262144 : Rat), (2072510069097/320000000000 : Rat), (1036363339543/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14921746538031257216800207379629140142477471970285761514821006840302610859749040949976347507635292169678776979607736869176411541381524357376492261982605177942730861109622327318139272409430446190585492653226296593668192950303735895840344579880948748336592694766415944769541739107855337324867/3044205922792666707190691567689552933983128164537501312238603541808944251527330148517734578439348151170143941994708417733071582576408932922357950796601372274850394506002320098511780766641406847346844630922391948484501682843810116863330609972966761147946380810912494525205900800000000000000 : Rat)⟩
def anchor := endpoints base 0 (577369940757/32000000000 : Rat)
theorem core_eq : coreData 650 = base := by
  unfold coreData
  simp only [show 650 < NP by decide, ite_true, C650.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99064304831 + excess anchor 99064304831 ≤ 1509681270729 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1509681270729+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b7 : blockOK 1024 67568960 67634945 = true := by
  have ha : logLo 67568960 1024 = (92306410000551/5120000000000 : Rat) := lo_bits CapPoints.e67568960 (by decide +kernel)
  have hb : logHi 67634945 1024 = (721197980773/40000000000 : Rat) := hi_bits CapPoints.e67634945 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b8 : blockOK 1024 67634945 67700994 = true := by
  have ha : logLo 67634945 1024 = (36923950294581/2048000000000 : Rat) := lo_bits CapPoints.e67634945 (by decide +kernel)
  have hb : logHi 67700994 1024 = (2884900227339/160000000000 : Rat) := hi_bits CapPoints.e67700994 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b9 : blockOK 1024 67700994 67767108 = true := by
  have ha : logLo 67700994 1024 = (46156670736177/2560000000000 : Rat) := lo_bits CapPoints.e67700994 (by decide +kernel)
  have hb : logHi 67767108 1024 = (2885116835833/160000000000 : Rat) := hi_bits CapPoints.e67767108 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b10 : blockOK 1024 67767108 67833286 = true := by
  have ha : logLo 67767108 1024 = (92320272944157/5120000000000 : Rat) := lo_bits CapPoints.e67767108 (by decide +kernel)
  have hb : logHi 67833286 1024 = (36065314251/2000000000 : Rat) := hi_bits CapPoints.e67833286 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b11 : blockOK 1024 67833286 67899529 = true := by
  have ha : logLo 67833286 1024 = (184647477360117/10240000000000 : Rat) := lo_bits CapPoints.e67833286 (by decide +kernel)
  have hb : logHi 67899529 1024 = (1442720874287/80000000000 : Rat) := hi_bits CapPoints.e67899529 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b12 : blockOK 1024 67899529 67965837 = true := by
  have ha : logLo 67899529 1024 = (184661340303723/10240000000000 : Rat) := lo_bits CapPoints.e67899529 (by decide +kernel)
  have hb : logHi 67965837 1024 = (2885550052821/160000000000 : Rat) := hi_bits CapPoints.e67965837 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b13 : blockOK 1024 67965837 68032209 = true := by
  have ha : logLo 67965837 1024 = (92334135887763/5120000000000 : Rat) := lo_bits CapPoints.e67965837 (by decide +kernel)
  have hb : logHi 68032209 1024 = (577153332263/32000000000 : Rat) := hi_bits CapPoints.e68032209 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b14 : blockOK 1024 68032209 68098646 = true := by
  have ha : logLo 68032209 1024 = (46170533679783/2560000000000 : Rat) := lo_bits CapPoints.e68032209 (by decide +kernel)
  have hb : logHi 68098646 1024 = (1442937482781/80000000000 : Rat) := hi_bits CapPoints.e68098646 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b15 : blockOK 1024 68098646 68165148 = true := by
  have ha : logLo 68098646 1024 = (36937813238187/2048000000000 : Rat) := lo_bits CapPoints.e68098646 (by decide +kernel)
  have hb : logHi 68165148 1024 = (360761446757/20000000000 : Rat) := hi_bits CapPoints.e68165148 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b16 : blockOK 1024 68165148 68231715 = true := by
  have ha : logLo 68165148 1024 = (184702929134541/10240000000000 : Rat) := lo_bits CapPoints.e68165148 (by decide +kernel)
  have hb : logHi 68231715 1024 = (2886199878303/160000000000 : Rat) := hi_bits CapPoints.e68231715 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b17 : blockOK 1024 68231715 68298347 = true := by
  have ha : logLo 68231715 1024 = (23088732575793/1280000000000 : Rat) := lo_bits CapPoints.e68231715 (by decide +kernel)
  have hb : logHi 68298347 1024 = (57726163651/3200000000 : Rat) := hi_bits CapPoints.e68298347 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b18 : blockOK 1024 68298347 68365044 = true := by
  have ha : logLo 68298347 1024 = (184716792078147/10240000000000 : Rat) := lo_bits CapPoints.e68298347 (by decide +kernel)
  have hb : logHi 68365044 1024 = (721631197761/40000000000 : Rat) := hi_bits CapPoints.e68365044 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b19 : blockOK 1024 68365044 68431806 = true := by
  have ha : logLo 68365044 1024 = (184730655021753/10240000000000 : Rat) := lo_bits CapPoints.e68365044 (by decide +kernel)
  have hb : logHi 68431806 1024 = (2886633095291/160000000000 : Rat) := hi_bits CapPoints.e68431806 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b20 : blockOK 1024 68431806 68498633 = true := by
  have ha : logLo 68431806 1024 = (46184396623389/2560000000000 : Rat) := lo_bits CapPoints.e68431806 (by decide +kernel)
  have hb : logHi 68498633 1024 = (577369940757/32000000000 : Rat) := hi_bits CapPoints.e68498633 (by decide +kernel)
  have hd := mkBD_endpoints (x := 650) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99064304831) (cap := 1509681270729) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N650
namespace N651
def base : BD := ⟨651, (26754103/1048576 : Rat), (3344263/131072 : Rat), (6633418515471/1024000000000 : Rat), (1036579948037/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3731611802223594886730291617007673868078460733088492720623707410661015540943797974922643497683856064452946307054513979709264233827520985239025503192146918779871636273431521884211779780345606081768486294811422332806753770175527268020639243593080836166671983543947651912948446403139398940923/761051480698166676797672891922388233495782041134375328059650885452236062881832537129433644609837037792535985498677104433267895644102233230589487699150343068712598626500580024627945191660351711836711157730597987121125420710952529215832652493241690286986595202728123631301475200000000000000 : Rat)⟩
def anchor := endpoints base 0 (115560631549/6400000000 : Rat)
theorem core_eq : coreData 651 = base := by
  unfold coreData
  simp only [show 651 < NP by decide, ite_true, C651.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99121443577 + excess anchor 99121443577 ≤ 1510533677586 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1510533677586+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b21 : blockOK 1024 68498633 68565526 = true := by
  have ha : logLo 68498633 1024 = (92375724718581/5120000000000 : Rat) := lo_bits CapPoints.e68498633 (by decide +kernel)
  have hb : logHi 68565526 1024 = (90217437751/5000000000 : Rat) := hi_bits CapPoints.e68565526 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b22 : blockOK 1024 68565526 68632484 = true := by
  have ha : logLo 68565526 1024 = (36951676181793/2048000000000 : Rat) := lo_bits CapPoints.e68565526 (by decide +kernel)
  have hb : logHi 68632484 1024 = (1443587308263/80000000000 : Rat) := hi_bits CapPoints.e68632484 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b23 : blockOK 1024 68632484 68699507 = true := by
  have ha : logLo 68632484 1024 = (184772243852571/10240000000000 : Rat) := lo_bits CapPoints.e68632484 (by decide +kernel)
  have hb : logHi 68699507 1024 = (2887282920773/160000000000 : Rat) := hi_bits CapPoints.e68699507 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b24 : blockOK 1024 68699507 68766596 = true := by
  have ha : logLo 68699507 1024 = (92389587662187/5120000000000 : Rat) := lo_bits CapPoints.e68699507 (by decide +kernel)
  have hb : logHi 68766596 1024 = (2887499529267/160000000000 : Rat) := hi_bits CapPoints.e68766596 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b25 : blockOK 1024 68766596 68833750 = true := by
  have ha : logLo 68766596 1024 = (9239651913399/512000000000 : Rat) := lo_bits CapPoints.e68766596 (by decide +kernel)
  have hb : logHi 68833750 1024 = (1443803916757/80000000000 : Rat) := hi_bits CapPoints.e68833750 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b26 : blockOK 1024 68833750 68900970 = true := by
  have ha : logLo 68833750 1024 = (184799969739783/10240000000000 : Rat) := lo_bits CapPoints.e68833750 (by decide +kernel)
  have hb : logHi 68900970 1024 = (2887716137761/160000000000 : Rat) := hi_bits CapPoints.e68900970 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b27 : blockOK 1024 68900970 68968256 = true := by
  have ha : logLo 68900970 1024 = (92403450605793/5120000000000 : Rat) := lo_bits CapPoints.e68900970 (by decide +kernel)
  have hb : logHi 68968256 1024 = (577586549251/32000000000 : Rat) := hi_bits CapPoints.e68968256 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b28 : blockOK 1024 68968256 69035607 = true := by
  have ha : logLo 68968256 1024 = (23102595519399/1280000000000 : Rat) := lo_bits CapPoints.e68968256 (by decide +kernel)
  have hb : logHi 69035607 1024 = (1444020525251/80000000000 : Rat) := hi_bits CapPoints.e69035607 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b29 : blockOK 1024 69035607 69103024 = true := by
  have ha : logLo 69035607 1024 = (36965539125399/2048000000000 : Rat) := lo_bits CapPoints.e69035607 (by decide +kernel)
  have hb : logHi 69103024 1024 = (722064414749/40000000000 : Rat) := hi_bits CapPoints.e69103024 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b30 : blockOK 1024 69103024 69170507 = true := by
  have ha : logLo 69103024 1024 = (184841558570601/10240000000000 : Rat) := lo_bits CapPoints.e69103024 (by decide +kernel)
  have hb : logHi 69170507 1024 = (2888365963243/160000000000 : Rat) := hi_bits CapPoints.e69170507 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b31 : blockOK 1024 69170507 69238056 = true := by
  have ha : logLo 69170507 1024 = (46212122510601/2560000000000 : Rat) := lo_bits CapPoints.e69170507 (by decide +kernel)
  have hb : logHi 69238056 1024 = (2888582571737/160000000000 : Rat) := hi_bits CapPoints.e69238056 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b32 : blockOK 1024 69238056 69305671 = true := by
  have ha : logLo 69238056 1024 = (18486235298601/1024000000000 : Rat) := lo_bits CapPoints.e69238056 (by decide +kernel)
  have hb : logHi 69305671 1024 = (180543179749/10000000000 : Rat) := hi_bits CapPoints.e69305671 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b33 : blockOK 1024 69305671 69373352 = true := by
  have ha : logLo 69305671 1024 = (184869284457813/10240000000000 : Rat) := lo_bits CapPoints.e69305671 (by decide +kernel)
  have hb : logHi 69373352 1024 = (1444453742239/80000000000 : Rat) := hi_bits CapPoints.e69373352 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b34 : blockOK 1024 69373352 69441099 = true := by
  have ha : logLo 69373352 1024 = (184883147401419/10240000000000 : Rat) := lo_bits CapPoints.e69373352 (by decide +kernel)
  have hb : logHi 69441099 1024 = (115560631549/6400000000 : Rat) := hi_bits CapPoints.e69441099 (by decide +kernel)
  have hd := mkBD_endpoints (x := 651) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99121443577) (cap := 1510533677586) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N651
namespace N652
def base : BD := ⟨652, (6693661/262144 : Rat), (26774645/1048576 : Rat), (66354979570119/10240000000000 : Rat), (518452430389/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (29862266921043450856353447682874308013319836555948236516486545240876907602449151030406446183971111881532942731272637550187670637655639444264186657472416525591400067456370715387068779232853148619538976683376670930592785942873367115200200011380823031709332634045119653565746559654736258966759/6088411845585333414381383135379105867966256329075002624477207083617888503054660297035469156878696302340287883989416835466143165152817865844715901593202744549700789012004640197023561533282813694693689261844783896969003365687620233726661219945933522295892761621824989050411801600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2891398482159/160000000000 : Rat)
theorem core_eq : coreData 652 = base := by
  unfold coreData
  simp only [show 652 < NP by decide, ite_true, C652.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99193647145 + excess anchor 99193647145 ≤ 1511555417428 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1511555417428+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b35 : blockOK 1024 69441099 69508912 = true := by
  have ha : logLo 69441099 1024 = (92445039436611/5120000000000 : Rat) := lo_bits CapPoints.e69441099 (by decide +kernel)
  have hb : logHi 69508912 1024 = (722281023243/40000000000 : Rat) := hi_bits CapPoints.e69508912 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b36 : blockOK 1024 69508912 69576791 = true := by
  have ha : logLo 69508912 1024 = (7395880413801/409600000000 : Rat) := lo_bits CapPoints.e69508912 (by decide +kernel)
  have hb : logHi 69576791 1024 = (1444670350733/80000000000 : Rat) := hi_bits CapPoints.e69576791 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b37 : blockOK 1024 69576791 69644737 = true := by
  have ha : logLo 69576791 1024 = (184910873288631/10240000000000 : Rat) := lo_bits CapPoints.e69576791 (by decide +kernel)
  have hb : logHi 69644737 1024 = (2889449005713/160000000000 : Rat) := hi_bits CapPoints.e69644737 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b38 : blockOK 1024 69644737 69712749 = true := by
  have ha : logLo 69644737 1024 = (92458902380217/5120000000000 : Rat) := lo_bits CapPoints.e69644737 (by decide +kernel)
  have hb : logHi 69712749 1024 = (2889665614207/160000000000 : Rat) := hi_bits CapPoints.e69712749 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b39 : blockOK 1024 69712749 69780827 = true := by
  have ha : logLo 69712749 1024 = (4623291692601/256000000000 : Rat) := lo_bits CapPoints.e69712749 (by decide +kernel)
  have hb : logHi 69780827 1024 = (1444886959227/80000000000 : Rat) := hi_bits CapPoints.e69780827 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b40 : blockOK 1024 69780827 69848972 = true := by
  have ha : logLo 69780827 1024 = (184938599175843/10240000000000 : Rat) := lo_bits CapPoints.e69780827 (by decide +kernel)
  have hb : logHi 69848972 1024 = (722497631737/40000000000 : Rat) := hi_bits CapPoints.e69848972 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b41 : blockOK 1024 69848972 69917183 = true := by
  have ha : logLo 69848972 1024 = (184952462119449/10240000000000 : Rat) := lo_bits CapPoints.e69848972 (by decide +kernel)
  have hb : logHi 69917183 1024 = (578019766239/32000000000 : Rat) := hi_bits CapPoints.e69917183 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b42 : blockOK 1024 69917183 69985461 = true := by
  have ha : logLo 69917183 1024 = (46239848397813/2560000000000 : Rat) := lo_bits CapPoints.e69917183 (by decide +kernel)
  have hb : logHi 69985461 1024 = (2890315439689/160000000000 : Rat) := hi_bits CapPoints.e69985461 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b43 : blockOK 1024 69985461 70053806 = true := by
  have ha : logLo 69985461 1024 = (92486628267429/5120000000000 : Rat) := lo_bits CapPoints.e69985461 (by decide +kernel)
  have hb : logHi 70053806 1024 = (45162870999/2500000000 : Rat) := hi_bits CapPoints.e70053806 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b44 : blockOK 1024 70053806 70122217 = true := by
  have ha : logLo 70053806 1024 = (184980188006661/10240000000000 : Rat) := lo_bits CapPoints.e70053806 (by decide +kernel)
  have hb : logHi 70122217 1024 = (2890532048183/160000000000 : Rat) := hi_bits CapPoints.e70122217 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b45 : blockOK 1024 70122217 70190695 = true := by
  have ha : logLo 70122217 1024 = (2890423741851/160000000000 : Rat) := lo_bits CapPoints.e70122217 (by decide +kernel)
  have hb : logHi 70190695 1024 = (2890748656677/160000000000 : Rat) := hi_bits CapPoints.e70190695 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b46 : blockOK 1024 70190695 70259240 = true := by
  have ha : logLo 70190695 1024 = (18500098242207/1024000000000 : Rat) := lo_bits CapPoints.e70190695 (by decide +kernel)
  have hb : logHi 70259240 1024 = (722714240231/40000000000 : Rat) := hi_bits CapPoints.e70259240 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b47 : blockOK 1024 70259240 70327852 = true := by
  have ha : logLo 70259240 1024 = (185007913893873/10240000000000 : Rat) := lo_bits CapPoints.e70259240 (by decide +kernel)
  have hb : logHi 70327852 1024 = (1445536784709/80000000000 : Rat) := hi_bits CapPoints.e70327852 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b48 : blockOK 1024 70327852 70396531 = true := by
  have ha : logLo 70327852 1024 = (185021776837479/10240000000000 : Rat) := lo_bits CapPoints.e70327852 (by decide +kernel)
  have hb : logHi 70396531 1024 = (578236374733/32000000000 : Rat) := hi_bits CapPoints.e70396531 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b49 : blockOK 1024 70396531 70465277 = true := by
  have ha : logLo 70396531 1024 = (92514354154641/5120000000000 : Rat) := lo_bits CapPoints.e70396531 (by decide +kernel)
  have hb : logHi 70465277 1024 = (2891398482159/160000000000 : Rat) := hi_bits CapPoints.e70465277 (by decide +kernel)
  have hd := mkBD_endpoints (x := 652) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99193647145) (cap := 1511555417428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N652
namespace N653
def base : BD := ⟨653, (26795169/1048576 : Rat), (13397585/524288 : Rat), (2654753700549/409600000000 : Rat), (129640183659/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (609567556220630554581048032409129129513013855344738447765318337480653705511199784070402452748775234682750404826237829972464824429038267006114205647479062386425443945346126465367585594487518416438392155367040355757356851076022647074049113568994632456029439515561145533971812653819565375260211/124241654223975709987220099606329879118186418215186772305738007050077537265459161686380042482555896419631499632659037298730983963899689574893733866886293505967331725776219689020512052538552416957343096499520121397523724931063000394484680519521705939350561666845366182809965826400000000000000 : Rat)⟩
def anchor := endpoints base 0 (2893564567099/160000000000 : Rat)
theorem core_eq : coreData 653 = base := by
  unfold coreData
  simp only [show 653 < NP by decide, ite_true, C653.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99250766329 + excess anchor 99250766329 ≤ 1512407276345 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1512407276345+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b50 : blockOK 1024 70465277 70534090 = true := by
  have ha : logLo 70465277 1024 = (23130321406611/1280000000000 : Rat) := lo_bits CapPoints.e70465277 (by decide +kernel)
  have hb : logHi 70534090 1024 = (1445753393203/80000000000 : Rat) := hi_bits CapPoints.e70534090 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b51 : blockOK 1024 70534090 70602970 = true := by
  have ha : logLo 70534090 1024 = (185049502724691/10240000000000 : Rat) := lo_bits CapPoints.e70534090 (by decide +kernel)
  have hb : logHi 70602970 1024 = (2891615090653/160000000000 : Rat) := hi_bits CapPoints.e70602970 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b52 : blockOK 1024 70602970 70671918 = true := by
  have ha : logLo 70602970 1024 = (92528217098247/5120000000000 : Rat) := lo_bits CapPoints.e70602970 (by decide +kernel)
  have hb : logHi 70671918 1024 = (2891831699147/160000000000 : Rat) := hi_bits CapPoints.e70671918 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b53 : blockOK 1024 70671918 70740933 = true := by
  have ha : logLo 70671918 1024 = (1850702971401/102400000000 : Rat) := lo_bits CapPoints.e70671918 (by decide +kernel)
  have hb : logHi 70740933 1024 = (1445970001697/80000000000 : Rat) := hi_bits CapPoints.e70740933 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b54 : blockOK 1024 70740933 70810015 = true := by
  have ha : logLo 70740933 1024 = (185077228611903/10240000000000 : Rat) := lo_bits CapPoints.e70740933 (by decide +kernel)
  have hb : logHi 70810015 1024 = (180759788243/10000000000 : Rat) := hi_bits CapPoints.e70810015 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b55 : blockOK 1024 70810015 70879165 = true := by
  have ha : logLo 70810015 1024 = (185091091555509/10240000000000 : Rat) := lo_bits CapPoints.e70810015 (by decide +kernel)
  have hb : logHi 70879165 1024 = (578452983227/32000000000 : Rat) := hi_bits CapPoints.e70879165 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b56 : blockOK 1024 70879165 70948382 = true := by
  have ha : logLo 70879165 1024 = (11568626439207/640000000000 : Rat) := lo_bits CapPoints.e70879165 (by decide +kernel)
  have hb : logHi 70948382 1024 = (2892481524629/160000000000 : Rat) := hi_bits CapPoints.e70948382 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b57 : blockOK 1024 70948382 71017667 = true := by
  have ha : logLo 70948382 1024 = (92555942985459/5120000000000 : Rat) := lo_bits CapPoints.e70948382 (by decide +kernel)
  have hb : logHi 71017667 1024 = (723147457219/40000000000 : Rat) := hi_bits CapPoints.e71017667 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b58 : blockOK 1024 71017667 71087020 = true := by
  have ha : logLo 71017667 1024 = (185118817442721/10240000000000 : Rat) := lo_bits CapPoints.e71017667 (by decide +kernel)
  have hb : logHi 71087020 1024 = (289280643737/16000000000 : Rat) := hi_bits CapPoints.e71087020 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b59 : blockOK 1024 71087020 71156440 = true := by
  have ha : logLo 71087020 1024 = (185132680386327/10240000000000 : Rat) := lo_bits CapPoints.e71087020 (by decide +kernel)
  have hb : logHi 71156440 1024 = (2892914741617/160000000000 : Rat) := hi_bits CapPoints.e71156440 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b60 : blockOK 1024 71156440 71225928 = true := by
  have ha : logLo 71156440 1024 = (18513961185813/1024000000000 : Rat) := lo_bits CapPoints.e71156440 (by decide +kernel)
  have hb : logHi 71225928 1024 = (361627880733/20000000000 : Rat) := hi_bits CapPoints.e71225928 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b61 : blockOK 1024 71225928 71295484 = true := by
  have ha : logLo 71225928 1024 = (185146543329933/10240000000000 : Rat) := lo_bits CapPoints.e71225928 (by decide +kernel)
  have hb : logHi 71295484 1024 = (1446619827179/80000000000 : Rat) := hi_bits CapPoints.e71295484 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b62 : blockOK 1024 71295484 71365108 = true := by
  have ha : logLo 71295484 1024 = (185160406273539/10240000000000 : Rat) := lo_bits CapPoints.e71295484 (by decide +kernel)
  have hb : logHi 71365108 1024 = (578669591721/32000000000 : Rat) := hi_bits CapPoints.e71365108 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b63 : blockOK 1024 71365108 71434800 = true := by
  have ha : logLo 71365108 1024 = (92583668872671/5120000000000 : Rat) := lo_bits CapPoints.e71365108 (by decide +kernel)
  have hb : logHi 71434800 1024 = (2893564567099/160000000000 : Rat) := hi_bits CapPoints.e71434800 (by decide +kernel)
  have hd := mkBD_endpoints (x := 653) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99250766329) (cap := 1512407276345) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N653
namespace N654
def base : BD := ⟨654, (13407839/524288 : Rat), (26815679/1048576 : Rat), (66382705457331/10240000000000 : Rat), (518669038883/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4878076244402532682557553297592626403060819834125651710189554545272769629130427974031038754529212682079142727812301788513679326558253379337158243217888242072966137705422036893554306088341227941452258632803266004756173534633932105157496993801260498585346339530599591935044595340135852534951063/993933233791805679897760796850639032945491345721494178445904056400620298123673293491040339860447171357051997061272298389847871711197516599149870935090348047738653806209757512164096420308419335658744771996160971180189799448504003155877444156173647514804493334762929462479726611200000000000000 : Rat)⟩
def anchor := endpoints base 0 (180976396737/10000000000 : Rat)
theorem core_eq : coreData 654 = base := by
  unfold coreData
  simp only [show 654 < NP by decide, ite_true, C654.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99307873121 + excess anchor 99307873121 ≤ 1513258829368 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1513258829368+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b64 : blockOK 1024 71434800 71504560 = true := by
  have ha : logLo 71434800 1024 = (46295300172237/2560000000000 : Rat) := lo_bits CapPoints.e71434800 (by decide +kernel)
  have hb : logHi 71504560 1024 = (1446836435673/80000000000 : Rat) := hi_bits CapPoints.e71504560 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b65 : blockOK 1024 71504560 71574388 = true := by
  have ha : logLo 71504560 1024 = (185188132160751/10240000000000 : Rat) := lo_bits CapPoints.e71504560 (by decide +kernel)
  have hb : logHi 71574388 1024 = (18086809249/1000000000 : Rat) := hi_bits CapPoints.e71574388 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b66 : blockOK 1024 71574388 71644284 = true := by
  have ha : logLo 71574388 1024 = (185201995104357/10240000000000 : Rat) := lo_bits CapPoints.e71574388 (by decide +kernel)
  have hb : logHi 71644284 1024 = (2893997784087/160000000000 : Rat) := hi_bits CapPoints.e71644284 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b67 : blockOK 1024 71644284 71714249 = true := by
  have ha : logLo 71644284 1024 = (1157555791101/64000000000 : Rat) := lo_bits CapPoints.e71644284 (by decide +kernel)
  have hb : logHi 71714249 1024 = (2894214392581/160000000000 : Rat) := hi_bits CapPoints.e71714249 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b68 : blockOK 1024 71714249 71784282 = true := by
  have ha : logLo 71714249 1024 = (92611394759883/5120000000000 : Rat) := lo_bits CapPoints.e71714249 (by decide +kernel)
  have hb : logHi 71784282 1024 = (723580674207/40000000000 : Rat) := hi_bits CapPoints.e71784282 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b69 : blockOK 1024 71784282 71854383 = true := by
  have ha : logLo 71784282 1024 = (185229720991569/10240000000000 : Rat) := lo_bits CapPoints.e71784282 (by decide +kernel)
  have hb : logHi 71854383 1024 = (115777240043/6400000000 : Rat) := hi_bits CapPoints.e71854383 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b70 : blockOK 1024 71854383 71924553 = true := by
  have ha : logLo 71854383 1024 = (46309163115843/2560000000000 : Rat) := lo_bits CapPoints.e71854383 (by decide +kernel)
  have hb : logHi 71924553 1024 = (2894647609569/160000000000 : Rat) := hi_bits CapPoints.e71924553 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b71 : blockOK 1024 71924553 71994791 = true := by
  have ha : logLo 71924553 1024 = (92625257703489/5120000000000 : Rat) := lo_bits CapPoints.e71924553 (by decide +kernel)
  have hb : logHi 71994791 1024 = (361844489227/20000000000 : Rat) := hi_bits CapPoints.e71994791 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b72 : blockOK 1024 71994791 72065098 = true := by
  have ha : logLo 71994791 1024 = (185257446878781/10240000000000 : Rat) := lo_bits CapPoints.e71994791 (by decide +kernel)
  have hb : logHi 72065098 1024 = (289497252231/16000000000 : Rat) := hi_bits CapPoints.e72065098 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b73 : blockOK 1024 72065098 72135474 = true := by
  have ha : logLo 72065098 1024 = (185271309822387/10240000000000 : Rat) := lo_bits CapPoints.e72065098 (by decide +kernel)
  have hb : logHi 72135474 1024 = (2895080826557/160000000000 : Rat) := hi_bits CapPoints.e72135474 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b74 : blockOK 1024 72135474 72205918 = true := by
  have ha : logLo 72135474 1024 = (18527824129419/1024000000000 : Rat) := lo_bits CapPoints.e72135474 (by decide +kernel)
  have hb : logHi 72205918 1024 = (2895297435051/160000000000 : Rat) := hi_bits CapPoints.e72205918 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b75 : blockOK 1024 72205918 72276431 = true := by
  have ha : logLo 72205918 1024 = (46323026059449/2560000000000 : Rat) := lo_bits CapPoints.e72205918 (by decide +kernel)
  have hb : logHi 72276431 1024 = (1447702869649/80000000000 : Rat) := hi_bits CapPoints.e72276431 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b76 : blockOK 1024 72276431 72347013 = true := by
  have ha : logLo 72276431 1024 = (185299035709599/10240000000000 : Rat) := lo_bits CapPoints.e72276431 (by decide +kernel)
  have hb : logHi 72347013 1024 = (180976396737/10000000000 : Rat) := hi_bits CapPoints.e72347013 (by decide +kernel)
  have hd := mkBD_endpoints (x := 654) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99307873121) (cap := 1513258829368) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N654
namespace N655
def base : BD := ⟨655, (26836171/1048576 : Rat), (6709043/262144 : Rat), (66396568400937/10240000000000 : Rat), (51877734313/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1219901837397686538799192668681627771995254947601312513664852805426659434088584777881227586933056626785049837086345158625853555847671569974451286956705037681203507232138877710568230999216614480895188424453913402955970531786275147034799045270084264198219549647607954954797550153184841830288797/248483308447951419974440199212659758236372836430373544611476014100155074530918323372760084965111792839262999265318074597461967927799379149787467733772587011934663451552439378041024105077104833914686192999040242795047449862126000788969361039043411878701123333690732365619931652800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2897896736979/160000000000 : Rat)
theorem core_eq : coreData 655 = base := by
  unfold coreData
  simp only [show 655 < NP by decide, ite_true, C655.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99364967518 + excess anchor 99364967518 ≤ 1514110076428 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1514110076428+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b77 : blockOK 1024 72347013 72417664 = true := by
  have ha : logLo 72347013 1024 = (37062579730641/2048000000000 : Rat) := lo_bits CapPoints.e72347013 (by decide +kernel)
  have hb : logHi 72417664 1024 = (2895730652039/160000000000 : Rat) := hi_bits CapPoints.e72417664 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b78 : blockOK 1024 72417664 72488384 = true := by
  have ha : logLo 72417664 1024 = (11582489382813/640000000000 : Rat) := lo_bits CapPoints.e72417664 (by decide +kernel)
  have hb : logHi 72488384 1024 = (1447919478143/80000000000 : Rat) := hi_bits CapPoints.e72488384 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b79 : blockOK 1024 72488384 72559173 = true := by
  have ha : logLo 72488384 1024 = (185326761596811/10240000000000 : Rat) := lo_bits CapPoints.e72488384 (by decide +kernel)
  have hb : logHi 72559173 1024 = (144802778239/8000000000 : Rat) := hi_bits CapPoints.e72559173 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b80 : blockOK 1024 72559173 72630031 = true := by
  have ha : logLo 72559173 1024 = (185340624540417/10240000000000 : Rat) := lo_bits CapPoints.e72559173 (by decide +kernel)
  have hb : logHi 72630031 1024 = (2896163869027/160000000000 : Rat) := hi_bits CapPoints.e72630031 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b81 : blockOK 1024 72630031 72700958 = true := by
  have ha : logLo 72630031 1024 = (9267377800611/512000000000 : Rat) := lo_bits CapPoints.e72630031 (by decide +kernel)
  have hb : logHi 72700958 1024 = (2896380477521/160000000000 : Rat) := hi_bits CapPoints.e72700958 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b82 : blockOK 1024 72700958 72771955 = true := by
  have ha : logLo 72700958 1024 = (92680709477913/5120000000000 : Rat) := lo_bits CapPoints.e72700958 (by decide +kernel)
  have hb : logHi 72771955 1024 = (362061097721/20000000000 : Rat) := hi_bits CapPoints.e72771955 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b83 : blockOK 1024 72771955 72843021 = true := by
  have ha : logLo 72771955 1024 = (185368350427629/10240000000000 : Rat) := lo_bits CapPoints.e72771955 (by decide +kernel)
  have hb : logHi 72843021 1024 = (1448352695131/80000000000 : Rat) := hi_bits CapPoints.e72843021 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b84 : blockOK 1024 72843021 72914156 = true := by
  have ha : logLo 72843021 1024 = (37076442674247/2048000000000 : Rat) := lo_bits CapPoints.e72843021 (by decide +kernel)
  have hb : logHi 72914156 1024 = (2896813694509/160000000000 : Rat) := hi_bits CapPoints.e72914156 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b85 : blockOK 1024 72914156 72985361 = true := by
  have ha : logLo 72914156 1024 = (92694572421519/5120000000000 : Rat) := lo_bits CapPoints.e72914156 (by decide +kernel)
  have hb : logHi 72985361 1024 = (2897030303003/160000000000 : Rat) := hi_bits CapPoints.e72985361 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b86 : blockOK 1024 72985361 73056635 = true := by
  have ha : logLo 72985361 1024 = (46350751946661/2560000000000 : Rat) := lo_bits CapPoints.e72985361 (by decide +kernel)
  have hb : logHi 73056635 1024 = (11588554429/640000000 : Rat) := hi_bits CapPoints.e73056635 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b87 : blockOK 1024 73056635 73127979 = true := by
  have ha : logLo 73056635 1024 = (185409939258447/10240000000000 : Rat) := lo_bits CapPoints.e73056635 (by decide +kernel)
  have hb : logHi 73127979 1024 = (2897246911497/160000000000 : Rat) := hi_bits CapPoints.e73127979 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b88 : blockOK 1024 73127979 73199393 = true := by
  have ha : logLo 73127979 1024 = (741667482921/40960000000 : Rat) := lo_bits CapPoints.e73127979 (by decide +kernel)
  have hb : logHi 73199393 1024 = (2897463519991/160000000000 : Rat) := hi_bits CapPoints.e73199393 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b89 : blockOK 1024 73199393 73270876 = true := by
  have ha : logLo 73199393 1024 = (1448677606827/80000000000 : Rat) := lo_bits CapPoints.e73199393 (by decide +kernel)
  have hb : logHi 73270876 1024 = (1448785912119/80000000000 : Rat) := hi_bits CapPoints.e73270876 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b90 : blockOK 1024 73270876 73342429 = true := by
  have ha : logLo 73270876 1024 = (185437665145659/10240000000000 : Rat) := lo_bits CapPoints.e73270876 (by decide +kernel)
  have hb : logHi 73342429 1024 = (724447108183/40000000000 : Rat) := hi_bits CapPoints.e73342429 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b91 : blockOK 1024 73342429 73414052 = true := by
  have ha : logLo 73342429 1024 = (37090305617853/2048000000000 : Rat) := lo_bits CapPoints.e73342429 (by decide +kernel)
  have hb : logHi 73414052 1024 = (2897896736979/160000000000 : Rat) := hi_bits CapPoints.e73414052 (by decide +kernel)
  have hd := mkBD_endpoints (x := 655) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99364967518) (cap := 1514110076428) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N655
end W03Uniform.Budgets
