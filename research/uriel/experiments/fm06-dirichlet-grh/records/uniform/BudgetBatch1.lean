import BudgetBridge
import WeightData
import RemainderBits
import Ces656
import Ces657
import Ces658
import Ces659
import Ces660
import Ces661
import Ces662
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N656
def base : BD := ⟨656, (26856649/1048576 : Rat), (13428325/524288 : Rat), (33208681408173/5120000000000 : Rat), (1037879599001/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (39049070294202696206282069844709168995772679925764650648047073510089074355766882208308941586184288174071973199307356847701540891130503860727112836446774233338860046793435452134061149440486546416841587783965491029009123108652319191333462966697770467364072367078701839483170700612679556498235379/7951465870334445439182086374805112263563930765771953427567232451204962384989386347928322718883577370856415976490178387118782973689580132793198967480722784381909230449678060097312771362467354685269958175969287769441518395588032025247019553249389180118435946678103435699837812889600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2900062821919/160000000000 : Rat)
theorem core_eq : coreData 656 = base := by
  unfold coreData
  simp only [show 656 < NP by decide, ite_true, C656.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99437144306 + excess anchor 99437144306 ≤ 1515130830839 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1515130830839+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b92 : blockOK 1024 73414052 73485745 = true := by
  have ha : logLo 73414052 1024 = (46364614890267/2560000000000 : Rat) := lo_bits CapPoints.e73414052 (by decide +kernel)
  have hb : logHi 73485745 1024 = (2898113345473/160000000000 : Rat) := hi_bits CapPoints.e73485745 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b93 : blockOK 1024 73485745 73557508 = true := by
  have ha : logLo 73485745 1024 = (92736161252337/5120000000000 : Rat) := lo_bits CapPoints.e73485745 (by decide +kernel)
  have hb : logHi 73557508 1024 = (72455541243/4000000000 : Rat) := hi_bits CapPoints.e73557508 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b94 : blockOK 1024 73557508 73629341 = true := by
  have ha : logLo 73557508 1024 = (185479253976477/10240000000000 : Rat) := lo_bits CapPoints.e73557508 (by decide +kernel)
  have hb : logHi 73629341 1024 = (2898329953967/160000000000 : Rat) := hi_bits CapPoints.e73629341 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b95 : blockOK 1024 73629341 73701244 = true := by
  have ha : logLo 73629341 1024 = (4637154636207/256000000000 : Rat) := lo_bits CapPoints.e73629341 (by decide +kernel)
  have hb : logHi 73701244 1024 = (2898546562461/160000000000 : Rat) := hi_bits CapPoints.e73701244 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b96 : blockOK 1024 73701244 73773217 = true := by
  have ha : logLo 73701244 1024 = (92750024195943/5120000000000 : Rat) := lo_bits CapPoints.e73701244 (by decide +kernel)
  have hb : logHi 73773217 1024 = (724663716677/40000000000 : Rat) := hi_bits CapPoints.e73773217 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b97 : blockOK 1024 73773217 73845261 = true := by
  have ha : logLo 73773217 1024 = (185506979863689/10240000000000 : Rat) := lo_bits CapPoints.e73773217 (by decide +kernel)
  have hb : logHi 73845261 1024 = (1449435737601/80000000000 : Rat) := hi_bits CapPoints.e73845261 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b98 : blockOK 1024 73845261 73917375 = true := by
  have ha : logLo 73845261 1024 = (37104168561459/2048000000000 : Rat) := lo_bits CapPoints.e73845261 (by decide +kernel)
  have hb : logHi 73917375 1024 = (2898979779449/160000000000 : Rat) := hi_bits CapPoints.e73917375 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b99 : blockOK 1024 73917375 73989559 = true := by
  have ha : logLo 73917375 1024 = (92763887139549/5120000000000 : Rat) := lo_bits CapPoints.e73917375 (by decide +kernel)
  have hb : logHi 73989559 1024 = (2899196387943/160000000000 : Rat) := hi_bits CapPoints.e73989559 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b100 : blockOK 1024 73989559 74061814 = true := by
  have ha : logLo 73989559 1024 = (11596352326419/640000000000 : Rat) := lo_bits CapPoints.e73989559 (by decide +kernel)
  have hb : logHi 74061814 1024 = (289930469219/16000000000 : Rat) := hi_bits CapPoints.e74061814 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b101 : blockOK 1024 74061814 74134139 = true := by
  have ha : logLo 74061814 1024 = (185548568694507/10240000000000 : Rat) := lo_bits CapPoints.e74061814 (by decide +kernel)
  have hb : logHi 74134139 1024 = (724880325171/40000000000 : Rat) := hi_bits CapPoints.e74134139 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b102 : blockOK 1024 74134139 74206535 = true := by
  have ha : logLo 74134139 1024 = (185562431638113/10240000000000 : Rat) := lo_bits CapPoints.e74134139 (by decide +kernel)
  have hb : logHi 74206535 1024 = (2899629604931/160000000000 : Rat) := hi_bits CapPoints.e74206535 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b103 : blockOK 1024 74206535 74279002 = true := by
  have ha : logLo 74206535 1024 = (46392340777479/2560000000000 : Rat) := lo_bits CapPoints.e74206535 (by decide +kernel)
  have hb : logHi 74279002 1024 = (1449868954589/80000000000 : Rat) := hi_bits CapPoints.e74279002 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b104 : blockOK 1024 74279002 74351540 = true := by
  have ha : logLo 74279002 1024 = (185576294581719/10240000000000 : Rat) := lo_bits CapPoints.e74279002 (by decide +kernel)
  have hb : logHi 74351540 1024 = (362494314709/20000000000 : Rat) := hi_bits CapPoints.e74351540 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b105 : blockOK 1024 74351540 74424148 = true := by
  have ha : logLo 74351540 1024 = (7423606301013/409600000000 : Rat) := lo_bits CapPoints.e74351540 (by decide +kernel)
  have hb : logHi 74424148 1024 = (2900062821919/160000000000 : Rat) := hi_bits CapPoints.e74424148 (by decide +kernel)
  have hd := mkBD_endpoints (x := 656) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99437144306) (cap := 1515130830839) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N656
namespace N657
def base : BD := ⟨657, (26877111/1048576 : Rat), (3359639/131072 : Rat), (4151951609997/640000000000 : Rat), (207619241499/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (152582986789730947782361808532459995846611089474408481757886496643681529539273048140879477852436020660719797922383095862981182925442499991732502537609578364860153097694042739169390377201877077264869992603742742247567227765360514752069750186967921634720921238783022245703501403117159516283959/31060413555993927496805024901582469779546604553796693076434501762519384316364790421595010620638974104907874908164759324682745990974922393723433466721573376491832931444054922255128013134638104239335774124880030349380931232765750098621170129880426484837640416711341545702491456600000000000000 : Rat)⟩
def anchor := endpoints base 0 (1451168605553/80000000000 : Rat)
theorem core_eq : coreData 657 = base := by
  unfold coreData
  simp only [show 657 < NP by decide, ite_true, C657.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99494219114 + excess anchor 99494219114 ≤ 1515981529404 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1515981529404+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b106 : blockOK 1024 74424148 74496827 = true := by
  have ha : logLo 74424148 1024 = (23199636124641/1280000000000 : Rat) := lo_bits CapPoints.e74424148 (by decide +kernel)
  have hb : logHi 74496827 1024 = (2900279430413/160000000000 : Rat) := hi_bits CapPoints.e74496827 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b107 : blockOK 1024 74496827 74569577 = true := by
  have ha : logLo 74496827 1024 = (92805475970367/5120000000000 : Rat) := lo_bits CapPoints.e74496827 (by decide +kernel)
  have hb : logHi 74569577 1024 = (145019386733/8000000000 : Rat) := hi_bits CapPoints.e74569577 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b108 : blockOK 1024 74569577 74642398 = true := by
  have ha : logLo 74569577 1024 = (185617883412537/10240000000000 : Rat) := lo_bits CapPoints.e74569577 (by decide +kernel)
  have hb : logHi 74642398 1024 = (1450302171577/80000000000 : Rat) := hi_bits CapPoints.e74642398 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b109 : blockOK 1024 74642398 74715290 = true := by
  have ha : logLo 74642398 1024 = (185631746356143/10240000000000 : Rat) := lo_bits CapPoints.e74642398 (by decide +kernel)
  have hb : logHi 74715290 1024 = (2900712647401/160000000000 : Rat) := hi_bits CapPoints.e74715290 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b110 : blockOK 1024 74715290 74788254 = true := by
  have ha : logLo 74715290 1024 = (92819338913973/5120000000000 : Rat) := lo_bits CapPoints.e74715290 (by decide +kernel)
  have hb : logHi 74788254 1024 = (580185851179/32000000000 : Rat) := hi_bits CapPoints.e74788254 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b111 : blockOK 1024 74788254 74861289 = true := by
  have ha : logLo 74788254 1024 = (5801641899111/320000000000 : Rat) := lo_bits CapPoints.e74788254 (by decide +kernel)
  have hb : logHi 74861289 1024 = (1450518780071/80000000000 : Rat) := hi_bits CapPoints.e74861289 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b112 : blockOK 1024 74861289 74934395 = true := by
  have ha : logLo 74861289 1024 = (37131894448671/2048000000000 : Rat) := lo_bits CapPoints.e74861289 (by decide +kernel)
  have hb : logHi 74934395 1024 = (2901145864389/160000000000 : Rat) := hi_bits CapPoints.e74934395 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b113 : blockOK 1024 74934395 75007573 = true := by
  have ha : logLo 74934395 1024 = (92833201857579/5120000000000 : Rat) := lo_bits CapPoints.e74934395 (by decide +kernel)
  have hb : logHi 75007573 1024 = (2901362472883/160000000000 : Rat) := hi_bits CapPoints.e75007573 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b114 : blockOK 1024 75007573 75080822 = true := by
  have ha : logLo 75007573 1024 = (46420066664691/2560000000000 : Rat) := lo_bits CapPoints.e75007573 (by decide +kernel)
  have hb : logHi 75080822 1024 = (290147077713/16000000000 : Rat) := hi_bits CapPoints.e75080822 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b115 : blockOK 1024 75080822 75154143 = true := by
  have ha : logLo 75080822 1024 = (185687198130567/10240000000000 : Rat) := lo_bits CapPoints.e75080822 (by decide +kernel)
  have hb : logHi 75154143 1024 = (362710923203/20000000000 : Rat) := hi_bits CapPoints.e75154143 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b116 : blockOK 1024 75154143 75227535 = true := by
  have ha : logLo 75154143 1024 = (185701061074173/10240000000000 : Rat) := lo_bits CapPoints.e75154143 (by decide +kernel)
  have hb : logHi 75227535 1024 = (2901795689871/160000000000 : Rat) := hi_bits CapPoints.e75227535 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b117 : blockOK 1024 75227535 75300999 = true := by
  have ha : logLo 75227535 1024 = (23213499068247/1280000000000 : Rat) := lo_bits CapPoints.e75227535 (by decide +kernel)
  have hb : logHi 75300999 1024 = (580402459673/32000000000 : Rat) := hi_bits CapPoints.e75300999 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b118 : blockOK 1024 75300999 75374535 = true := by
  have ha : logLo 75300999 1024 = (92860927744791/5120000000000 : Rat) := lo_bits CapPoints.e75300999 (by decide +kernel)
  have hb : logHi 75374535 1024 = (725530150653/40000000000 : Rat) := hi_bits CapPoints.e75374535 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b119 : blockOK 1024 75374535 75448142 = true := by
  have ha : logLo 75374535 1024 = (37145757392277/2048000000000 : Rat) := lo_bits CapPoints.e75374535 (by decide +kernel)
  have hb : logHi 75448142 1024 = (1451168605553/80000000000 : Rat) := hi_bits CapPoints.e75448142 (by decide +kernel)
  have hd := mkBD_endpoints (x := 657) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99494219114) (cap := 1515981529404) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N657
namespace N658
def base : BD := ⟨658, (13448779/524288 : Rat), (26897559/1048576 : Rat), (33222544351779/5120000000000 : Rat), (1038312815989/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (229556118886427557388401399850480431978924524021944749129696527360444061206747770510454791048008440462003161478368653809650459041164637362338929579483718853703799543912671572971536594747473609903731660765500325831925621297742053614691778042314999326635097296278212039265773539145042836275186211/46714861988214866955194757451980034548438093248910226386957490650829154011812644794078895973441017053781443861879798024322849970426283280160043933949246358243716728891858603071712531754495708775961004283819565645468920574079688148326239875340161433195811186733857684736547150726400000000000000 : Rat)⟩
def anchor := endpoints base 0 (1452251648023/80000000000 : Rat)
theorem core_eq : coreData 658 = base := by
  unfold coreData
  simp only [show 658 < NP by decide, ite_true, C658.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99551282824 + excess anchor 99551282824 ≤ 1516831946694 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1516831946694+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b120 : blockOK 1024 75448142 75521821 = true := by
  have ha : logLo 75448142 1024 = (185742649904991/10240000000000 : Rat) := lo_bits CapPoints.e75448142 (by decide +kernel)
  have hb : logHi 75521821 1024 = (2902445515353/160000000000 : Rat) := hi_bits CapPoints.e75521821 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b121 : blockOK 1024 75521821 75595572 = true := by
  have ha : logLo 75521821 1024 = (92874790688397/5120000000000 : Rat) := lo_bits CapPoints.e75521821 (by decide +kernel)
  have hb : logHi 75595572 1024 = (7256384549/400000000 : Rat) := hi_bits CapPoints.e75595572 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b122 : blockOK 1024 75595572 75669395 = true := by
  have ha : logLo 75595572 1024 = (185756512848597/10240000000000 : Rat) := lo_bits CapPoints.e75595572 (by decide +kernel)
  have hb : logHi 75669395 1024 = (1451385214047/80000000000 : Rat) := hi_bits CapPoints.e75669395 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b123 : blockOK 1024 75669395 75743290 = true := by
  have ha : logLo 75669395 1024 = (185770375792203/10240000000000 : Rat) := lo_bits CapPoints.e75669395 (by decide +kernel)
  have hb : logHi 75743290 1024 = (2902878732341/160000000000 : Rat) := hi_bits CapPoints.e75743290 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b124 : blockOK 1024 75743290 75817258 = true := by
  have ha : logLo 75743290 1024 = (92888653632003/5120000000000 : Rat) := lo_bits CapPoints.e75743290 (by decide +kernel)
  have hb : logHi 75817258 1024 = (580619068167/32000000000 : Rat) := hi_bits CapPoints.e75817258 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b125 : blockOK 1024 75817258 75891298 = true := by
  have ha : logLo 75817258 1024 = (46447792551903/2560000000000 : Rat) := lo_bits CapPoints.e75817258 (by decide +kernel)
  have hb : logHi 75891298 1024 = (1451601822541/80000000000 : Rat) := hi_bits CapPoints.e75891298 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b126 : blockOK 1024 75891298 75965410 = true := by
  have ha : logLo 75891298 1024 = (37159620335883/2048000000000 : Rat) := lo_bits CapPoints.e75891298 (by decide +kernel)
  have hb : logHi 75965410 1024 = (362927531697/20000000000 : Rat) := hi_bits CapPoints.e75965410 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b127 : blockOK 1024 75965410 76039594 = true := by
  have ha : logLo 75965410 1024 = (185811964623021/10240000000000 : Rat) := lo_bits CapPoints.e75965410 (by decide +kernel)
  have hb : logHi 76039594 1024 = (2903528557823/160000000000 : Rat) := hi_bits CapPoints.e76039594 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b128 : blockOK 1024 76039594 76113851 = true := by
  have ha : logLo 76039594 1024 = (23227362011853/1280000000000 : Rat) := lo_bits CapPoints.e76039594 (by decide +kernel)
  have hb : logHi 76113851 1024 = (2903745166317/160000000000 : Rat) := hi_bits CapPoints.e76113851 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b129 : blockOK 1024 76113851 76188180 = true := by
  have ha : logLo 76113851 1024 = (18583275903843/1024000000000 : Rat) := lo_bits CapPoints.e76113851 (by decide +kernel)
  have hb : logHi 76188180 1024 = (725963367641/40000000000 : Rat) := hi_bits CapPoints.e76188180 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b130 : blockOK 1024 76188180 76262582 = true := by
  have ha : logLo 76188180 1024 = (185839690510233/10240000000000 : Rat) := lo_bits CapPoints.e76188180 (by decide +kernel)
  have hb : logHi 76262582 1024 = (2903961774811/160000000000 : Rat) := hi_bits CapPoints.e76262582 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b131 : blockOK 1024 76262582 76337057 = true := by
  have ha : logLo 76262582 1024 = (46461655495509/2560000000000 : Rat) := lo_bits CapPoints.e76262582 (by decide +kernel)
  have hb : logHi 76337057 1024 = (580835676661/32000000000 : Rat) := hi_bits CapPoints.e76337057 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b132 : blockOK 1024 76337057 76411604 = true := by
  have ha : logLo 76337057 1024 = (92930242462821/5120000000000 : Rat) := lo_bits CapPoints.e76337057 (by decide +kernel)
  have hb : logHi 76411604 1024 = (45379479493/2500000000 : Rat) := hi_bits CapPoints.e76411604 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b133 : blockOK 1024 76411604 76486224 = true := by
  have ha : logLo 76411604 1024 = (37173483279489/2048000000000 : Rat) := lo_bits CapPoints.e76411604 (by decide +kernel)
  have hb : logHi 76486224 1024 = (1452251648023/80000000000 : Rat) := hi_bits CapPoints.e76486224 (by decide +kernel)
  have hd := mkBD_endpoints (x := 658) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99551282824) (cap := 1516831946694) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N658
namespace N659
def base : BD := ⟨659, (26917989/1048576 : Rat), (13458995/524288 : Rat), (16614737911791/2560000000000 : Rat), (1038529424483/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (804916653638167040174716133306753285682683781876122263788424265163918309188815252544721001743655358641278872468535024811724115832026681579826473718710088090221632125908812373726440340659249351221964944233230427570265999949459509765963839313501599174352519042903919351442811399231509436337814973/163750500267199985763156091281142780677769699207616165898962693292002194115875175102648895992008671481074316515844611159727436864419790859709941236556134840864943214573057550129034885245812085549778201186367520001936269459141034519930808924729608428064040276902192628943534959195200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1453334690493/80000000000 : Rat)
theorem core_eq : coreData 659 = base := by
  unfold coreData
  simp only [show 659 < NP by decide, ite_true, C659.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99608334125 + excess anchor 99608334125 ≤ 1517682057741 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1517682057741+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b134 : blockOK 1024 76486224 76560917 = true := by
  have ha : logLo 76486224 1024 = (185881279341051/10240000000000 : Rat) := lo_bits CapPoints.e76486224 (by decide +kernel)
  have hb : logHi 76560917 1024 = (2904611600293/160000000000 : Rat) := hi_bits CapPoints.e76560917 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b135 : blockOK 1024 76560917 76635683 = true := by
  have ha : logLo 76560917 1024 = (92944105406427/5120000000000 : Rat) := lo_bits CapPoints.e76560917 (by decide +kernel)
  have hb : logHi 76635683 1024 = (2904828208787/160000000000 : Rat) := hi_bits CapPoints.e76635683 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b136 : blockOK 1024 76635683 76710522 = true := by
  have ha : logLo 76635683 1024 = (9295103687823/512000000000 : Rat) := lo_bits CapPoints.e76635683 (by decide +kernel)
  have hb : logHi 76710522 1024 = (1452468256517/80000000000 : Rat) := hi_bits CapPoints.e76710522 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b137 : blockOK 1024 76710522 76785434 = true := by
  have ha : logLo 76710522 1024 = (185909005228263/10240000000000 : Rat) := lo_bits CapPoints.e76710522 (by decide +kernel)
  have hb : logHi 76785434 1024 = (2905044817281/160000000000 : Rat) := hi_bits CapPoints.e76785434 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b138 : blockOK 1024 76785434 76860419 = true := by
  have ha : logLo 76785434 1024 = (92957968350033/5120000000000 : Rat) := lo_bits CapPoints.e76785434 (by decide +kernel)
  have hb : logHi 76860419 1024 = (116210457031/6400000000 : Rat) := hi_bits CapPoints.e76860419 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b139 : blockOK 1024 76860419 76935478 = true := by
  have ha : logLo 76860419 1024 = (23241224955459/1280000000000 : Rat) := lo_bits CapPoints.e76860419 (by decide +kernel)
  have hb : logHi 76935478 1024 = (1452684865011/80000000000 : Rat) := hi_bits CapPoints.e76935478 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b140 : blockOK 1024 76935478 77010610 = true := by
  have ha : logLo 76935478 1024 = (7437469244619/409600000000 : Rat) := lo_bits CapPoints.e76935478 (by decide +kernel)
  have hb : logHi 77010610 1024 = (726396584629/40000000000 : Rat) := hi_bits CapPoints.e77010610 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b141 : blockOK 1024 77010610 77085815 = true := by
  have ha : logLo 77010610 1024 = (185950594059081/10240000000000 : Rat) := lo_bits CapPoints.e77010610 (by decide +kernel)
  have hb : logHi 77085815 1024 = (2905694642763/160000000000 : Rat) := hi_bits CapPoints.e77085815 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b142 : blockOK 1024 77085815 77161094 = true := by
  have ha : logLo 77085815 1024 = (46489381382721/2560000000000 : Rat) := lo_bits CapPoints.e77085815 (by decide +kernel)
  have hb : logHi 77161094 1024 = (2905911251257/160000000000 : Rat) := hi_bits CapPoints.e77161094 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b143 : blockOK 1024 77161094 77236446 = true := by
  have ha : logLo 77161094 1024 = (18597138847449/1024000000000 : Rat) := lo_bits CapPoints.e77161094 (by decide +kernel)
  have hb : logHi 77236446 1024 = (181626222219/10000000000 : Rat) := hi_bits CapPoints.e77236446 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b144 : blockOK 1024 77236446 77311872 = true := by
  have ha : logLo 77236446 1024 = (185978319946293/10240000000000 : Rat) := lo_bits CapPoints.e77236446 (by decide +kernel)
  have hb : logHi 77311872 1024 = (1453118081999/80000000000 : Rat) := hi_bits CapPoints.e77311872 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b145 : blockOK 1024 77311872 77387371 = true := by
  have ha : logLo 77311872 1024 = (185992182889899/10240000000000 : Rat) := lo_bits CapPoints.e77311872 (by decide +kernel)
  have hb : logHi 77387371 1024 = (581268893649/32000000000 : Rat) := hi_bits CapPoints.e77387371 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b146 : blockOK 1024 77387371 77462944 = true := by
  have ha : logLo 77387371 1024 = (92999557180851/5120000000000 : Rat) := lo_bits CapPoints.e77387371 (by decide +kernel)
  have hb : logHi 77462944 1024 = (726613193123/40000000000 : Rat) := hi_bits CapPoints.e77462944 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b147 : blockOK 1024 77462944 77538591 = true := by
  have ha : logLo 77462944 1024 = (37201209166701/2048000000000 : Rat) := lo_bits CapPoints.e77462944 (by decide +kernel)
  have hb : logHi 77538591 1024 = (1453334690493/80000000000 : Rat) := hi_bits CapPoints.e77538591 (by decide +kernel)
  have hd := mkBD_endpoints (x := 659) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99608334125) (cap := 1517682057741) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N659
namespace N660
def base : BD := ⟨660, (26938405/1048576 : Rat), (13469203/524288 : Rat), (66479746062573/10240000000000 : Rat), (129856792153/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6441340290582179696449718216848065383659217255699735320086327677350719658137223261084817235133912310000226883104693642938075403019517702161800020921966121276822247801119879507847457534306332362028251161464054891427789054594095749407248195539511056031570948292666481441709495195560681044460309659/1310004002137599886105248730249142245422157593660929327191701546336017552927001400821191167936069371848594532126756889277819494915358326877679529892449078726919545716584460401032279081966496684398225609490940160015490155673128276159446471397836867424512322215217541031548279673561600000000000000 : Rat)⟩
def anchor := endpoints base 0 (145452603721/8000000000 : Rat)
theorem core_eq : coreData 660 = base := by
  unfold coreData
  simp only [show 660 < NP by decide, ite_true, C660.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99680485389 + excess anchor 99680485389 ≤ 1518701850542 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1518701850542+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b148 : blockOK 1024 77538591 77614312 = true := by
  have ha : logLo 77538591 1024 = (186019908777111/10240000000000 : Rat) := lo_bits CapPoints.e77538591 (by decide +kernel)
  have hb : logHi 77614312 1024 = (2906777685233/160000000000 : Rat) := hi_bits CapPoints.e77614312 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b149 : blockOK 1024 77614312 77690107 = true := by
  have ha : logLo 77614312 1024 = (93013420124457/5120000000000 : Rat) := lo_bits CapPoints.e77614312 (by decide +kernel)
  have hb : logHi 77690107 1024 = (2906994293727/160000000000 : Rat) := hi_bits CapPoints.e77690107 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b150 : blockOK 1024 77690107 77765976 = true := by
  have ha : logLo 77690107 1024 = (4651017579813/256000000000 : Rat) := lo_bits CapPoints.e77690107 (by decide +kernel)
  have hb : logHi 77765976 1024 = (1453551298987/80000000000 : Rat) := hi_bits CapPoints.e77765976 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b151 : blockOK 1024 77765976 77841919 = true := by
  have ha : logLo 77765976 1024 = (186047634664323/10240000000000 : Rat) := lo_bits CapPoints.e77765976 (by decide +kernel)
  have hb : logHi 77841919 1024 = (726829801617/40000000000 : Rat) := hi_bits CapPoints.e77841919 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b152 : blockOK 1024 77841919 77917936 = true := by
  have ha : logLo 77841919 1024 = (186061497607929/10240000000000 : Rat) := lo_bits CapPoints.e77841919 (by decide +kernel)
  have hb : logHi 77917936 1024 = (581485502143/32000000000 : Rat) := hi_bits CapPoints.e77917936 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b153 : blockOK 1024 77917936 77994027 = true := by
  have ha : logLo 77917936 1024 = (46517107269933/2560000000000 : Rat) := lo_bits CapPoints.e77917936 (by decide +kernel)
  have hb : logHi 77994027 1024 = (2907644119209/160000000000 : Rat) := hi_bits CapPoints.e77994027 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b154 : blockOK 1024 77994027 78070193 = true := by
  have ha : logLo 77994027 1024 = (93041146011669/5120000000000 : Rat) := lo_bits CapPoints.e77994027 (by decide +kernel)
  have hb : logHi 78070193 1024 = (90867263233/5000000000 : Rat) := hi_bits CapPoints.e78070193 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b155 : blockOK 1024 78070193 78146433 = true := by
  have ha : logLo 78070193 1024 = (186089223495141/10240000000000 : Rat) := lo_bits CapPoints.e78070193 (by decide +kernel)
  have hb : logHi 78146433 1024 = (2907860727703/160000000000 : Rat) := hi_bits CapPoints.e78146433 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b156 : blockOK 1024 78146433 78222747 = true := by
  have ha : logLo 78146433 1024 = (5815504842717/320000000000 : Rat) := lo_bits CapPoints.e78146433 (by decide +kernel)
  have hb : logHi 78222747 1024 = (2908077336197/160000000000 : Rat) := hi_bits CapPoints.e78222747 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b157 : blockOK 1024 78222747 78299136 = true := by
  have ha : logLo 78222747 1024 = (3722200358211/204800000000 : Rat) := lo_bits CapPoints.e78222747 (by decide +kernel)
  have hb : logHi 78299136 1024 = (727046410111/40000000000 : Rat) := hi_bits CapPoints.e78299136 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b158 : blockOK 1024 78299136 78375600 = true := by
  have ha : logLo 78299136 1024 = (186116949382353/10240000000000 : Rat) := lo_bits CapPoints.e78299136 (by decide +kernel)
  have hb : logHi 78375600 1024 = (1454201124469/80000000000 : Rat) := hi_bits CapPoints.e78375600 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b159 : blockOK 1024 78375600 78452138 = true := by
  have ha : logLo 78375600 1024 = (186130812325959/10240000000000 : Rat) := lo_bits CapPoints.e78375600 (by decide +kernel)
  have hb : logHi 78452138 1024 = (581702110637/32000000000 : Rat) := hi_bits CapPoints.e78452138 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b160 : blockOK 1024 78452138 78528751 = true := by
  have ha : logLo 78452138 1024 = (93068871898881/5120000000000 : Rat) := lo_bits CapPoints.e78452138 (by decide +kernel)
  have hb : logHi 78528751 1024 = (2908727161679/160000000000 : Rat) := hi_bits CapPoints.e78528751 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b161 : blockOK 1024 78528751 78605439 = true := by
  have ha : logLo 78528751 1024 = (23268950842671/1280000000000 : Rat) := lo_bits CapPoints.e78528751 (by decide +kernel)
  have hb : logHi 78605439 1024 = (1454417732963/80000000000 : Rat) := hi_bits CapPoints.e78605439 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b162 : blockOK 1024 78605439 78682202 = true := by
  have ha : logLo 78605439 1024 = (186158538213171/10240000000000 : Rat) := lo_bits CapPoints.e78605439 (by decide +kernel)
  have hb : logHi 78682202 1024 = (145452603721/8000000000 : Rat) := hi_bits CapPoints.e78682202 (by decide +kernel)
  have hd := mkBD_endpoints (x := 660) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99680485389) (cap := 1518701850542) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N660
namespace N661
def base : BD := ⟨661, (26958805/1048576 : Rat), (13479403/524288 : Rat), (66493609006179/10240000000000 : Rat), (519535472859/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (16636908537453361576220799185336886657465069841690367374302264875620205557412893332875740739000832806419833086109683429183007786403588677987229914734201936225612978631589773890909572145815609914980829480995943916149371876291624428638305692388180324665965513094258955790039187349185864180916594579/3382471271144349705920193010526105563375180349257321426850448133312920322206046585714091257834929120280941350530415249268119867730671304945883473667612660306616483276024720019852876848358805892137605968255904085039996066015381994302320771851445974092197831969760916491614894000875850000000000000 : Rat)⟩
def anchor := endpoints base 0 (2274389187/125000000 : Rat)
theorem core_eq : coreData 661 = base := by
  unfold coreData
  simp only [show 661 < NP by decide, ite_true, C661.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99737517074 + excess anchor 99737517074 ≤ 1519551412552 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1519551412552+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b163 : blockOK 1024 78682202 78759040 = true := by
  have ha : logLo 78682202 1024 = (186172401156777/10240000000000 : Rat) := lo_bits CapPoints.e78682202 (by decide +kernel)
  have hb : logHi 78759040 1024 = (2909160378667/160000000000 : Rat) := hi_bits CapPoints.e78759040 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b164 : blockOK 1024 78759040 78835953 = true := by
  have ha : logLo 78759040 1024 = (9308966631429/512000000000 : Rat) := lo_bits CapPoints.e78759040 (by decide +kernel)
  have hb : logHi 78835953 1024 = (1454634341457/80000000000 : Rat) := hi_bits CapPoints.e78835953 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b165 : blockOK 1024 78835953 78912941 = true := by
  have ha : logLo 78835953 1024 = (186186264100383/10240000000000 : Rat) := lo_bits CapPoints.e78835953 (by decide +kernel)
  have hb : logHi 78912941 1024 = (181842830713/10000000000 : Rat) := hi_bits CapPoints.e78912941 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b166 : blockOK 1024 78912941 78990004 = true := by
  have ha : logLo 78912941 1024 = (186200127043989/10240000000000 : Rat) := lo_bits CapPoints.e78912941 (by decide +kernel)
  have hb : logHi 78990004 1024 = (581918719131/32000000000 : Rat) := hi_bits CapPoints.e78990004 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b167 : blockOK 1024 78990004 79067142 = true := by
  have ha : logLo 78990004 1024 = (11637941157237/640000000000 : Rat) := lo_bits CapPoints.e78990004 (by decide +kernel)
  have hb : logHi 79067142 1024 = (2909810204149/160000000000 : Rat) := hi_bits CapPoints.e79067142 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b168 : blockOK 1024 79067142 79144356 = true := by
  have ha : logLo 79067142 1024 = (93110460729699/5120000000000 : Rat) := lo_bits CapPoints.e79067142 (by decide +kernel)
  have hb : logHi 79144356 1024 = (727479627099/40000000000 : Rat) := hi_bits CapPoints.e79144356 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b169 : blockOK 1024 79144356 79221645 = true := by
  have ha : logLo 79144356 1024 = (186227852931201/10240000000000 : Rat) := lo_bits CapPoints.e79144356 (by decide +kernel)
  have hb : logHi 79221645 1024 = (291013511689/16000000000 : Rat) := hi_bits CapPoints.e79221645 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b170 : blockOK 1024 79221645 79299009 = true := by
  have ha : logLo 79221645 1024 = (186241715874807/10240000000000 : Rat) := lo_bits CapPoints.e79221645 (by decide +kernel)
  have hb : logHi 79299009 1024 = (2910243421137/160000000000 : Rat) := hi_bits CapPoints.e79299009 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b171 : blockOK 1024 79299009 79376449 = true := by
  have ha : logLo 79299009 1024 = (18624864734661/1024000000000 : Rat) := lo_bits CapPoints.e79299009 (by decide +kernel)
  have hb : logHi 79376449 1024 = (2910460029631/160000000000 : Rat) := hi_bits CapPoints.e79376449 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b172 : blockOK 1024 79376449 79453965 = true := by
  have ha : logLo 79376449 1024 = (23282813786277/1280000000000 : Rat) := lo_bits CapPoints.e79376449 (by decide +kernel)
  have hb : logHi 79453965 1024 = (1455284166939/80000000000 : Rat) := hi_bits CapPoints.e79453965 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b173 : blockOK 1024 79453965 79531556 = true := by
  have ha : logLo 79453965 1024 = (186269441762019/10240000000000 : Rat) := lo_bits CapPoints.e79453965 (by decide +kernel)
  have hb : logHi 79531556 1024 = (4657082621/256000000 : Rat) := hi_bits CapPoints.e79531556 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b174 : blockOK 1024 79531556 79609223 = true := by
  have ha : logLo 79531556 1024 = (93138186616911/5120000000000 : Rat) := lo_bits CapPoints.e79531556 (by decide +kernel)
  have hb : logHi 79609223 1024 = (2910893246619/160000000000 : Rat) := hi_bits CapPoints.e79609223 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b175 : blockOK 1024 79609223 79686966 = true := by
  have ha : logLo 79609223 1024 = (46572559044357/2560000000000 : Rat) := lo_bits CapPoints.e79609223 (by decide +kernel)
  have hb : logHi 79686966 1024 = (1455500775433/80000000000 : Rat) := hi_bits CapPoints.e79686966 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b176 : blockOK 1024 79686966 79764785 = true := by
  have ha : logLo 79686966 1024 = (186297167649231/10240000000000 : Rat) := lo_bits CapPoints.e79686966 (by decide +kernel)
  have hb : logHi 79764785 1024 = (2274389187/125000000 : Rat) := hi_bits CapPoints.e79764785 (by decide +kernel)
  have hd := mkBD_endpoints (x := 661) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99737517074) (cap := 1519551412552) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N661
namespace N662
def base : BD := ⟨662, (13489595/524288 : Rat), (26979191/1048576 : Rat), (13301494389957/2048000000000 : Rat), (259821888553/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4260380092916379463464685252875980468771480285025950544976459054907193129149235406405007478786151330550975039506357873191521402521415679519278510689360585101772786020146133089087176100399039019388860002037061843245327795082056227913957254199734962424171633000884271491474651526144377149536464761599/865912645412953524715569410694683024224046169409874285273714722128107602484747925942807362005741854791920985735786303812638686139051854066146169258908841038493819718662328325082336473179854308387227127873511445770238992899937790541394117593970169367602644984258794621853412864224217600000000000000 : Rat)⟩
def anchor := endpoints base 0 (29133842443/1600000000 : Rat)
theorem core_eq : coreData 662 = base := by
  unfold coreData
  simp only [show 662 < NP by decide, ite_true, C662.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99794537648 + excess anchor 99794537648 ≤ 1520400693018 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1520400693018+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b177 : blockOK 1024 79764785 79842680 = true := by
  have ha : logLo 79764785 1024 = (186311030592837/10240000000000 : Rat) := lo_bits CapPoints.e79764785 (by decide +kernel)
  have hb : logHi 79842680 1024 = (2911326463607/160000000000 : Rat) := hi_bits CapPoints.e79842680 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b178 : blockOK 1024 79842680 79920651 = true := by
  have ha : logLo 79842680 1024 = (145560907863/8000000000 : Rat) := lo_bits CapPoints.e79842680 (by decide +kernel)
  have hb : logHi 79920651 1024 = (2911543072101/160000000000 : Rat) := hi_bits CapPoints.e79920651 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b179 : blockOK 1024 79920651 79998698 = true := by
  have ha : logLo 79920651 1024 = (93165912504123/5120000000000 : Rat) := lo_bits CapPoints.e79920651 (by decide +kernel)
  have hb : logHi 79998698 1024 = (727912844087/40000000000 : Rat) := hi_bits CapPoints.e79998698 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b180 : blockOK 1024 79998698 80076821 = true := by
  have ha : logLo 79998698 1024 = (186338756480049/10240000000000 : Rat) := lo_bits CapPoints.e79998698 (by decide +kernel)
  have hb : logHi 80076821 1024 = (582351936119/32000000000 : Rat) := hi_bits CapPoints.e80076821 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b181 : blockOK 1024 80076821 80155021 = true := by
  have ha : logLo 80076821 1024 = (46586421987963/2560000000000 : Rat) := lo_bits CapPoints.e80076821 (by decide +kernel)
  have hb : logHi 80155021 1024 = (2911976289089/160000000000 : Rat) := hi_bits CapPoints.e80155021 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b182 : blockOK 1024 80155021 80233297 = true := by
  have ha : logLo 80155021 1024 = (93179775447729/5120000000000 : Rat) := lo_bits CapPoints.e80155021 (by decide +kernel)
  have hb : logHi 80233297 1024 = (364010574167/20000000000 : Rat) := hi_bits CapPoints.e80233297 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b183 : blockOK 1024 80233297 80311649 = true := by
  have ha : logLo 80233297 1024 = (186366482367261/10240000000000 : Rat) := lo_bits CapPoints.e80233297 (by decide +kernel)
  have hb : logHi 80311649 1024 = (291230120183/16000000000 : Rat) := hi_bits CapPoints.e80311649 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b184 : blockOK 1024 80311649 80390078 = true := by
  have ha : logLo 80311649 1024 = (186380345310867/10240000000000 : Rat) := lo_bits CapPoints.e80311649 (by decide +kernel)
  have hb : logHi 80390078 1024 = (2912409506077/160000000000 : Rat) := hi_bits CapPoints.e80390078 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b185 : blockOK 1024 80390078 80468583 = true := by
  have ha : logLo 80390078 1024 = (18638727678267/1024000000000 : Rat) := lo_bits CapPoints.e80390078 (by decide +kernel)
  have hb : logHi 80468583 1024 = (2912626114571/160000000000 : Rat) := hi_bits CapPoints.e80468583 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b186 : blockOK 1024 80468583 80547165 = true := by
  have ha : logLo 80468583 1024 = (46600284931569/2560000000000 : Rat) := lo_bits CapPoints.e80468583 (by decide +kernel)
  have hb : logHi 80547165 1024 = (1456367209409/80000000000 : Rat) := hi_bits CapPoints.e80547165 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b187 : blockOK 1024 80547165 80625824 = true := by
  have ha : logLo 80547165 1024 = (186408071198079/10240000000000 : Rat) := lo_bits CapPoints.e80547165 (by decide +kernel)
  have hb : logHi 80625824 1024 = (182059439207/10000000000 : Rat) := hi_bits CapPoints.e80625824 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b188 : blockOK 1024 80625824 80704560 = true := by
  have ha : logLo 80625824 1024 = (37284386828337/2048000000000 : Rat) := lo_bits CapPoints.e80625824 (by decide +kernel)
  have hb : logHi 80704560 1024 = (2913059331559/160000000000 : Rat) := hi_bits CapPoints.e80704560 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b189 : blockOK 1024 80704560 80783373 = true := by
  have ha : logLo 80704560 1024 = (11651804100843/640000000000 : Rat) := lo_bits CapPoints.e80704560 (by decide +kernel)
  have hb : logHi 80783373 1024 = (1456583817903/80000000000 : Rat) := hi_bits CapPoints.e80783373 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b190 : blockOK 1024 80783373 80862263 = true := by
  have ha : logLo 80783373 1024 = (186435797085291/10240000000000 : Rat) := lo_bits CapPoints.e80783373 (by decide +kernel)
  have hb : logHi 80862263 1024 = (29133842443/1600000000 : Rat) := hi_bits CapPoints.e80862263 (by decide +kernel)
  have hd := mkBD_endpoints (x := 662) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99794537648) (cap := 1520400693018) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N662
end W03Uniform.Budgets
