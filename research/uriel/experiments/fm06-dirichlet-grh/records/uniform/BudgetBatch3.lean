import BudgetBridge
import WeightData
import RemainderBits
import Ces670
import Ces671
import Ces672
import Ces673
import Ces674
import Ces675
import Ces676
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N670
def base : BD := ⟨670, (6785429/262144 : Rat), (27141717/1048576 : Rat), (66632238442239/10240000000000 : Rat), (520618515329/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4270889064188245646967708503085610047617321599302680152373562124766368708426422814378841491763836170229255942366851760080641420223936305524723266677475593005277093688128208231325614812487761938106954567891249696021800166791616196089076167427991539662397652700303734093235529523775399270200592990099/865912645412953524715569410694683024224046169409874285273714722128107602484747925942807362005741854791920985735786303812638686139051854066146169258908841038493819718662328325082336473179854308387227127873511445770238992899937790541394117593970169367602644984258794621853412864224217600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2930821228067/160000000000 : Rat)
theorem core_eq : coreData 670 = base := by
  unfold coreData
  simp only [show 670 < NP by decide, ite_true, C670.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100280589663 + excess anchor 100280589663 ≤ 1527525204990 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1527525204990+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b289 : blockOK 1024 88979240 89066133 = true := by
  have ha : logLo 88979240 1024 = (1171418734707/64000000000 : Rat) := lo_bits CapPoints.e88979240 (by decide +kernel)
  have hb : logHi 89066133 1024 = (2928871751621/160000000000 : Rat) := hi_bits CapPoints.e89066133 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b290 : blockOK 1024 89066133 89153111 = true := by
  have ha : logLo 89066133 1024 = (93720430248363/5120000000000 : Rat) := lo_bits CapPoints.e89066133 (by decide +kernel)
  have hb : logHi 89153111 1024 = (732245013967/40000000000 : Rat) := hi_bits CapPoints.e89153111 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b291 : blockOK 1024 89153111 89240174 = true := by
  have ha : logLo 89153111 1024 = (187447791968529/10240000000000 : Rat) := lo_bits CapPoints.e89153111 (by decide +kernel)
  have hb : logHi 89240174 1024 = (1464598332181/80000000000 : Rat) := hi_bits CapPoints.e89240174 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b292 : blockOK 1024 89240174 89327322 = true := by
  have ha : logLo 89240174 1024 = (37492330982427/2048000000000 : Rat) := lo_bits CapPoints.e89240174 (by decide +kernel)
  have hb : logHi 89327322 1024 = (2929304968609/160000000000 : Rat) := hi_bits CapPoints.e89327322 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b293 : blockOK 1024 89327322 89414555 = true := by
  have ha : logLo 89327322 1024 = (93734293191969/5120000000000 : Rat) := lo_bits CapPoints.e89327322 (by decide +kernel)
  have hb : logHi 89414555 1024 = (366176659107/20000000000 : Rat) := hi_bits CapPoints.e89414555 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b294 : blockOK 1024 89414555 89501873 = true := by
  have ha : logLo 89414555 1024 = (187475517855741/10240000000000 : Rat) := lo_bits CapPoints.e89414555 (by decide +kernel)
  have hb : logHi 89501873 1024 = (58592597627/3200000000 : Rat) := hi_bits CapPoints.e89501873 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b295 : blockOK 1024 89501873 89589277 = true := by
  have ha : logLo 89501873 1024 = (187489380799347/10240000000000 : Rat) := lo_bits CapPoints.e89501873 (by decide +kernel)
  have hb : logHi 89589277 1024 = (2929738185597/160000000000 : Rat) := hi_bits CapPoints.e89589277 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b296 : blockOK 1024 89589277 89676766 = true := by
  have ha : logLo 89589277 1024 = (3749926245423/204800000000 : Rat) := lo_bits CapPoints.e89589277 (by decide +kernel)
  have hb : logHi 89676766 1024 = (2929954794091/160000000000 : Rat) := hi_bits CapPoints.e89676766 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b297 : blockOK 1024 89676766 89764340 = true := by
  have ha : logLo 89676766 1024 = (46877543803689/2560000000000 : Rat) := lo_bits CapPoints.e89676766 (by decide +kernel)
  have hb : logHi 89764340 1024 = (1465031549169/80000000000 : Rat) := hi_bits CapPoints.e89764340 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b298 : blockOK 1024 89764340 89852000 = true := by
  have ha : logLo 89764340 1024 = (187517106686559/10240000000000 : Rat) := lo_bits CapPoints.e89764340 (by decide +kernel)
  have hb : logHi 89852000 1024 = (183142481677/10000000000 : Rat) := hi_bits CapPoints.e89852000 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b299 : blockOK 1024 89852000 89939746 = true := by
  have ha : logLo 89852000 1024 = (37506193926033/2048000000000 : Rat) := lo_bits CapPoints.e89852000 (by decide +kernel)
  have hb : logHi 89939746 1024 = (2930388011079/160000000000 : Rat) := hi_bits CapPoints.e89939746 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b300 : blockOK 1024 89939746 90027577 = true := by
  have ha : logLo 89939746 1024 = (11721118818873/640000000000 : Rat) := lo_bits CapPoints.e89939746 (by decide +kernel)
  have hb : logHi 90027577 1024 = (2930604619573/160000000000 : Rat) := hi_bits CapPoints.e90027577 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b301 : blockOK 1024 90027577 90115494 = true := by
  have ha : logLo 90027577 1024 = (93775882022787/5120000000000 : Rat) := lo_bits CapPoints.e90027577 (by decide +kernel)
  have hb : logHi 90115494 1024 = (146535646191/8000000000 : Rat) := hi_bits CapPoints.e90115494 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b302 : blockOK 1024 90115494 90203497 = true := by
  have ha : logLo 90115494 1024 = (187558695517377/10240000000000 : Rat) := lo_bits CapPoints.e90115494 (by decide +kernel)
  have hb : logHi 90203497 1024 = (2930821228067/160000000000 : Rat) := hi_bits CapPoints.e90203497 (by decide +kernel)
  have hd := mkBD_endpoints (x := 670) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100280589663) (cap := 1527525204990) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N670
namespace N671
def base : BD := ⟨671, (6790491/262144 : Rat), (27161965/1048576 : Rat), (13329220277169/2048000000000 : Rat), (65090852447/10000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1068046266558517047615576594458007149627688584906295736682105240219478458472174726698225560934216650785100030566268032844331249789547258870730203240910074445065540731840366781385886118705152787628050983747936881836021237211676808845849924893375765603551426263796857714924274577033256330398492737431/216478161353238381178892352673670756056011542352468571318428680532026900621186981485701840501435463697980246433946575953159671534762963516536542314727210259623454929665582081270584118294963577096806781968377861442559748224984447635348529398492542341900661246064698655463353216056054400000000000000 : Rat)⟩
def anchor := endpoints base 0 (1466547808627/80000000000 : Rat)
theorem core_eq : coreData 671 = base := by
  unfold coreData
  simp only [show 671 < NP by decide, ite_true, C671.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100337515285 + excess anchor 100337515285 ≤ 1528371976293 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1528371976293+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b303 : blockOK 1024 90203497 90291586 = true := by
  have ha : logLo 90203497 1024 = (9378281349459/512000000000 : Rat) := lo_bits CapPoints.e90203497 (by decide +kernel)
  have hb : logHi 90291586 1024 = (2931037836561/160000000000 : Rat) := hi_bits CapPoints.e90291586 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b304 : blockOK 1024 90291586 90379761 = true := by
  have ha : logLo 90291586 1024 = (93789744966393/5120000000000 : Rat) := lo_bits CapPoints.e90291586 (by decide +kernel)
  have hb : logHi 90379761 1024 = (366393267601/20000000000 : Rat) := hi_bits CapPoints.e90379761 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b305 : blockOK 1024 90379761 90468022 = true := by
  have ha : logLo 90379761 1024 = (187586421404589/10240000000000 : Rat) := lo_bits CapPoints.e90379761 (by decide +kernel)
  have hb : logHi 90468022 1024 = (1465681374651/80000000000 : Rat) := hi_bits CapPoints.e90468022 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b306 : blockOK 1024 90468022 90556369 = true := by
  have ha : logLo 90468022 1024 = (37520056869639/2048000000000 : Rat) := lo_bits CapPoints.e90468022 (by decide +kernel)
  have hb : logHi 90556369 1024 = (2931471053549/160000000000 : Rat) := hi_bits CapPoints.e90556369 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b307 : blockOK 1024 90556369 90644802 = true := by
  have ha : logLo 90556369 1024 = (93803607909999/5120000000000 : Rat) := lo_bits CapPoints.e90556369 (by decide +kernel)
  have hb : logHi 90644802 1024 = (2931687662043/160000000000 : Rat) := hi_bits CapPoints.e90644802 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b308 : blockOK 1024 90644802 90733322 = true := by
  have ha : logLo 90644802 1024 = (46905269690901/2560000000000 : Rat) := lo_bits CapPoints.e90644802 (by decide +kernel)
  have hb : logHi 90733322 1024 = (293179596629/16000000000 : Rat) := hi_bits CapPoints.e90733322 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b309 : blockOK 1024 90733322 90821928 = true := by
  have ha : logLo 90733322 1024 = (187628010235407/10240000000000 : Rat) := lo_bits CapPoints.e90733322 (by decide +kernel)
  have hb : logHi 90821928 1024 = (45812696481/2500000000 : Rat) := hi_bits CapPoints.e90821928 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b310 : blockOK 1024 90821928 90910621 = true := by
  have ha : logLo 90821928 1024 = (187641873179013/10240000000000 : Rat) := lo_bits CapPoints.e90821928 (by decide +kernel)
  have hb : logHi 90910621 1024 = (2932120879031/160000000000 : Rat) := hi_bits CapPoints.e90910621 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b311 : blockOK 1024 90910621 90999400 = true := by
  have ha : logLo 90910621 1024 = (2932012572669/160000000000 : Rat) := lo_bits CapPoints.e90910621 (by decide +kernel)
  have hb : logHi 90999400 1024 = (1466114591639/80000000000 : Rat) := hi_bits CapPoints.e90999400 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b312 : blockOK 1024 90999400 91088266 = true := by
  have ha : logLo 90999400 1024 = (187655736122619/10240000000000 : Rat) := lo_bits CapPoints.e90999400 (by decide +kernel)
  have hb : logHi 91088266 1024 = (733111447943/40000000000 : Rat) := hi_bits CapPoints.e91088266 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b313 : blockOK 1024 91088266 91177219 = true := by
  have ha : logLo 91088266 1024 = (7506783962649/409600000000 : Rat) := lo_bits CapPoints.e91088266 (by decide +kernel)
  have hb : logHi 91177219 1024 = (2932554096019/160000000000 : Rat) := hi_bits CapPoints.e91177219 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b314 : blockOK 1024 91177219 91266259 = true := by
  have ha : logLo 91177219 1024 = (46919132634507/2560000000000 : Rat) := lo_bits CapPoints.e91177219 (by decide +kernel)
  have hb : logHi 91266259 1024 = (2932770704513/160000000000 : Rat) := hi_bits CapPoints.e91266259 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b315 : blockOK 1024 91266259 91355386 = true := by
  have ha : logLo 91266259 1024 = (93845196740817/5120000000000 : Rat) := lo_bits CapPoints.e91266259 (by decide +kernel)
  have hb : logHi 91355386 1024 = (73321975219/4000000000 : Rat) := hi_bits CapPoints.e91355386 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b316 : blockOK 1024 91355386 91444600 = true := by
  have ha : logLo 91355386 1024 = (187697324953437/10240000000000 : Rat) := lo_bits CapPoints.e91355386 (by decide +kernel)
  have hb : logHi 91444600 1024 = (1466547808627/80000000000 : Rat) := hi_bits CapPoints.e91444600 (by decide +kernel)
  have hd := mkBD_endpoints (x := 671) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100337515285) (cap := 1528371976293) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N671
namespace N672
def base : BD := ⟨672, (6795549/262144 : Rat), (27182197/1048576 : Rat), (66659964329451/10240000000000 : Rat), (520835123823/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (68375635378095117336477391951981515411853020291528566962363197759635555486498348744815500276502493984781321016522288596531914221910770498012265293411824578751813568511266413511697018115296658701326621911233044889551330704807101392972413444068732813953753068449000723124897646394881011203445516932459/13854602326607256395449110571114928387584738710557988564379435554049721639755966815084917792091869676670735771772580861002218978224829665058338708142541456615901115498597253201317383570877668934195634045976183132323823886399004648662305881503522709881642319748140713949654605827587481600000000000000 : Rat)⟩
def anchor := endpoints base 0 (1467630851097/80000000000 : Rat)
theorem core_eq : coreData 672 = base := by
  unfold coreData
  simp only [show 672 < NP by decide, ite_true, C672.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100394428454 + excess anchor 100394428454 ≤ 1529218440484 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1529218440484+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b317 : blockOK 1024 91444600 91533901 = true := by
  have ha : logLo 91444600 1024 = (187711187897043/10240000000000 : Rat) := lo_bits CapPoints.e91444600 (by decide +kernel)
  have hb : logHi 91533901 1024 = (2933203921501/160000000000 : Rat) := hi_bits CapPoints.e91533901 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b318 : blockOK 1024 91533901 91623289 = true := by
  have ha : logLo 91533901 1024 = (93859059684423/5120000000000 : Rat) := lo_bits CapPoints.e91533901 (by decide +kernel)
  have hb : logHi 91623289 1024 = (733328056437/40000000000 : Rat) := hi_bits CapPoints.e91623289 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b319 : blockOK 1024 91623289 91712764 = true := by
  have ha : logLo 91623289 1024 = (187725050840649/10240000000000 : Rat) := lo_bits CapPoints.e91623289 (by decide +kernel)
  have hb : logHi 91712764 1024 = (1466764417121/80000000000 : Rat) := hi_bits CapPoints.e91712764 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b320 : blockOK 1024 91712764 91802327 = true := by
  have ha : logLo 91712764 1024 = (37547782756851/2048000000000 : Rat) := lo_bits CapPoints.e91712764 (by decide +kernel)
  have hb : logHi 91802327 1024 = (2933637138489/160000000000 : Rat) := hi_bits CapPoints.e91802327 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b321 : blockOK 1024 91802327 91891977 = true := by
  have ha : logLo 91802327 1024 = (93872922628029/5120000000000 : Rat) := lo_bits CapPoints.e91802327 (by decide +kernel)
  have hb : logHi 91891977 1024 = (2933853746983/160000000000 : Rat) := hi_bits CapPoints.e91891977 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b322 : blockOK 1024 91891977 91981715 = true := by
  have ha : logLo 91891977 1024 = (11734981762479/640000000000 : Rat) := lo_bits CapPoints.e91891977 (by decide +kernel)
  have hb : logHi 91981715 1024 = (293396205123/16000000000 : Rat) := hi_bits CapPoints.e91981715 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b323 : blockOK 1024 91981715 92071540 = true := by
  have ha : logLo 91981715 1024 = (187766639671467/10240000000000 : Rat) := lo_bits CapPoints.e91981715 (by decide +kernel)
  have hb : logHi 92071540 1024 = (733544664931/40000000000 : Rat) := hi_bits CapPoints.e92071540 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b324 : blockOK 1024 92071540 92161453 = true := by
  have ha : logLo 92071540 1024 = (187780502615073/10240000000000 : Rat) := lo_bits CapPoints.e92071540 (by decide +kernel)
  have hb : logHi 92161453 1024 = (2934286963971/160000000000 : Rat) := hi_bits CapPoints.e92161453 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b325 : blockOK 1024 92161453 92251454 = true := by
  have ha : logLo 92161453 1024 = (46946858521719/2560000000000 : Rat) := lo_bits CapPoints.e92161453 (by decide +kernel)
  have hb : logHi 92251454 1024 = (586900714493/32000000000 : Rat) := hi_bits CapPoints.e92251454 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b326 : blockOK 1024 92251454 92341543 = true := by
  have ha : logLo 92251454 1024 = (93900648515241/5120000000000 : Rat) := lo_bits CapPoints.e92251454 (by decide +kernel)
  have hb : logHi 92341543 1024 = (366826484589/20000000000 : Rat) := hi_bits CapPoints.e92341543 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b327 : blockOK 1024 92341543 92431720 = true := by
  have ha : logLo 92341543 1024 = (37561645700457/2048000000000 : Rat) := lo_bits CapPoints.e92341543 (by decide +kernel)
  have hb : logHi 92431720 1024 = (2934720180959/160000000000 : Rat) := hi_bits CapPoints.e92431720 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b328 : blockOK 1024 92431720 92521985 = true := by
  have ha : logLo 92431720 1024 = (23476894996761/1280000000000 : Rat) := lo_bits CapPoints.e92431720 (by decide +kernel)
  have hb : logHi 92521985 1024 = (2934936789453/160000000000 : Rat) := hi_bits CapPoints.e92521985 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b329 : blockOK 1024 92521985 92612338 = true := by
  have ha : logLo 92521985 1024 = (93914511458847/5120000000000 : Rat) := lo_bits CapPoints.e92521985 (by decide +kernel)
  have hb : logHi 92612338 1024 = (29350450937/1600000000 : Rat) := hi_bits CapPoints.e92612338 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b330 : blockOK 1024 92612338 92702779 = true := by
  have ha : logLo 92612338 1024 = (187835954389497/10240000000000 : Rat) := lo_bits CapPoints.e92612338 (by decide +kernel)
  have hb : logHi 92702779 1024 = (1467630851097/80000000000 : Rat) := hi_bits CapPoints.e92702779 (by decide +kernel)
  have hd := mkBD_endpoints (x := 672) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100394428454) (cap := 1529218440484) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N672
namespace N673
def base : BD := ⟨673, (27202413/1048576 : Rat), (13601207/524288 : Rat), (66673827273057/10240000000000 : Rat), (52094342807/8000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (359614649039616262557986668055144513124367192824987733447967268382538309790818041013308077209846500501802810418501105244311965025669984877998802393498828100574553553835854286717853897385036156114718425020514147484303847315956995258427691360994125186522903707210661829454331166551593118787483614382719/72844901295364715266697276674690209412847884001605674248651250999027052059029419269938669328733033534370352925023022808238229471447737223314546488905706252363292583832468370347551555806255243693075482132359150375421355277707266629294780142592740498049572509300771097563418357202862305600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2937319482887/160000000000 : Rat)
theorem core_eq : coreData 673 = base := by
  unfold coreData
  simp only [show 673 < NP by decide, ite_true, C673.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100451330477 + excess anchor 100451330477 ≤ 1530064622414 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1530064622414+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b331 : blockOK 1024 92702779 92793309 = true := by
  have ha : logLo 92702779 1024 = (187849817333103/10240000000000 : Rat) := lo_bits CapPoints.e92702779 (by decide +kernel)
  have hb : logHi 92793309 1024 = (2935370006441/160000000000 : Rat) := hi_bits CapPoints.e92793309 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b332 : blockOK 1024 92793309 92883927 = true := by
  have ha : logLo 92793309 1024 = (93928374402453/5120000000000 : Rat) := lo_bits CapPoints.e92793309 (by decide +kernel)
  have hb : logHi 92883927 1024 = (587117322987/32000000000 : Rat) := hi_bits CapPoints.e92883927 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b333 : blockOK 1024 92883927 92974633 = true := by
  have ha : logLo 92883927 1024 = (5870956617141/320000000000 : Rat) := lo_bits CapPoints.e92883927 (by decide +kernel)
  have hb : logHi 92974633 1024 = (1467847459591/80000000000 : Rat) := hi_bits CapPoints.e92974633 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b334 : blockOK 1024 92974633 93065428 = true := by
  have ha : logLo 92974633 1024 = (37575508644063/2048000000000 : Rat) := lo_bits CapPoints.e92974633 (by decide +kernel)
  have hb : logHi 93065428 1024 = (733977881919/40000000000 : Rat) := hi_bits CapPoints.e93065428 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b335 : blockOK 1024 93065428 93156312 = true := by
  have ha : logLo 93065428 1024 = (187891406163921/10240000000000 : Rat) := lo_bits CapPoints.e93065428 (by decide +kernel)
  have hb : logHi 93156312 1024 = (2936019831923/160000000000 : Rat) := hi_bits CapPoints.e93156312 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b336 : blockOK 1024 93156312 93247284 = true := by
  have ha : logLo 93156312 1024 = (46974584408931/2560000000000 : Rat) := lo_bits CapPoints.e93156312 (by decide +kernel)
  have hb : logHi 93247284 1024 = (293612813617/16000000000 : Rat) := hi_bits CapPoints.e93247284 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b337 : blockOK 1024 93247284 93338345 = true := by
  have ha : logLo 93247284 1024 = (187905269107527/10240000000000 : Rat) := lo_bits CapPoints.e93247284 (by decide +kernel)
  have hb : logHi 93338345 1024 = (367043093083/20000000000 : Rat) := hi_bits CapPoints.e93338345 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b338 : blockOK 1024 93338345 93429495 = true := by
  have ha : logLo 93338345 1024 = (187919132051133/10240000000000 : Rat) := lo_bits CapPoints.e93338345 (by decide +kernel)
  have hb : logHi 93429495 1024 = (2936453048911/160000000000 : Rat) := hi_bits CapPoints.e93429495 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b339 : blockOK 1024 93429495 93520734 = true := by
  have ha : logLo 93429495 1024 = (23490757940367/1280000000000 : Rat) := lo_bits CapPoints.e93429495 (by decide +kernel)
  have hb : logHi 93520734 1024 = (587333931481/32000000000 : Rat) := hi_bits CapPoints.e93520734 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b340 : blockOK 1024 93520734 93612062 = true := by
  have ha : logLo 93520734 1024 = (93969963233271/5120000000000 : Rat) := lo_bits CapPoints.e93520734 (by decide +kernel)
  have hb : logHi 93612062 1024 = (734194490413/40000000000 : Rat) := hi_bits CapPoints.e93612062 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b341 : blockOK 1024 93612062 93703480 = true := by
  have ha : logLo 93612062 1024 = (37589371587669/2048000000000 : Rat) := lo_bits CapPoints.e93612062 (by decide +kernel)
  have hb : logHi 93703480 1024 = (1468497285073/80000000000 : Rat) := hi_bits CapPoints.e93703480 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b342 : blockOK 1024 93703480 93794987 = true := by
  have ha : logLo 93703480 1024 = (187960720881951/10240000000000 : Rat) := lo_bits CapPoints.e93703480 (by decide +kernel)
  have hb : logHi 93794987 1024 = (2937102874393/160000000000 : Rat) := hi_bits CapPoints.e93794987 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b343 : blockOK 1024 93794987 93886583 = true := by
  have ha : logLo 93794987 1024 = (93983826176877/5120000000000 : Rat) := lo_bits CapPoints.e93794987 (by decide +kernel)
  have hb : logHi 93886583 1024 = (2937319482887/160000000000 : Rat) := hi_bits CapPoints.e93886583 (by decide +kernel)
  have hd := mkBD_endpoints (x := 673) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100451330477) (cap := 1530064622414) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N673
namespace N674
def base : BD := ⟨674, (3402827/131072 : Rat), (27222617/1048576 : Rat), (33347310844233/5120000000000 : Rat), (1042211768881/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1438895006913192535229662910138087981909386681607610836780972928396200311929692492149604752256210076562660742122623045925707079526943213528318978033721624245645526039153329718930881726799975143080770576798596713843297573631925646052000568929665739431603294240026786086064854145440682682482638691197751/291379605181458861066789106698760837651391536006422696994605003996108208236117677079754677314932134137481411700092091232952917885790948893258185955622825009453170335329873481390206223225020974772301928529436601501685421110829066517179120570370961992198290037203084390253673428811449222400000000000000 : Rat)⟩
def anchor := endpoints base 0 (1469796936037/80000000000 : Rat)
theorem core_eq : coreData 674 = base := by
  unfold coreData
  simp only [show 674 < NP by decide, ite_true, C674.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100523394296 + excess anchor 100523394296 ≤ 1531081111778 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1531081111778+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b344 : blockOK 1024 93886583 93978269 = true := by
  have ha : logLo 93886583 1024 = (2349768941217/128000000000 : Rat) := lo_bits CapPoints.e93886583 (by decide +kernel)
  have hb : logHi 93978269 1024 = (1468713893567/80000000000 : Rat) := hi_bits CapPoints.e93978269 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b345 : blockOK 1024 93978269 94070044 = true := by
  have ha : logLo 93978269 1024 = (187988446769163/10240000000000 : Rat) := lo_bits CapPoints.e93978269 (by decide +kernel)
  have hb : logHi 94070044 1024 = (2937536091381/160000000000 : Rat) := hi_bits CapPoints.e94070044 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b346 : blockOK 1024 94070044 94161909 = true := by
  have ha : logLo 94070044 1024 = (93997689120483/5120000000000 : Rat) := lo_bits CapPoints.e94070044 (by decide +kernel)
  have hb : logHi 94161909 1024 = (23502021599/1280000000 : Rat) := hi_bits CapPoints.e94161909 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b347 : blockOK 1024 94161909 94253863 = true := by
  have ha : logLo 94161909 1024 = (47002310296143/2560000000000 : Rat) := lo_bits CapPoints.e94161909 (by decide +kernel)
  have hb : logHi 94253863 1024 = (1468930502061/80000000000 : Rat) := hi_bits CapPoints.e94253863 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b348 : blockOK 1024 94253863 94345907 = true := by
  have ha : logLo 94253863 1024 = (1504129381251/81920000000 : Rat) := lo_bits CapPoints.e94253863 (by decide +kernel)
  have hb : logHi 94345907 1024 = (367259701577/20000000000 : Rat) := hi_bits CapPoints.e94345907 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b349 : blockOK 1024 94345907 94438041 = true := by
  have ha : logLo 94345907 1024 = (188030035599981/10240000000000 : Rat) := lo_bits CapPoints.e94345907 (by decide +kernel)
  have hb : logHi 94438041 1024 = (2938185916863/160000000000 : Rat) := hi_bits CapPoints.e94438041 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b350 : blockOK 1024 94438041 94530265 = true := by
  have ha : logLo 94438041 1024 = (23504620883973/1280000000000 : Rat) := lo_bits CapPoints.e94438041 (by decide +kernel)
  have hb : logHi 94530265 1024 = (2938402525357/160000000000 : Rat) := hi_bits CapPoints.e94530265 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b351 : blockOK 1024 94530265 94622579 = true := by
  have ha : logLo 94530265 1024 = (18805083001539/1024000000000 : Rat) := lo_bits CapPoints.e94530265 (by decide +kernel)
  have hb : logHi 94622579 1024 = (734627707401/40000000000 : Rat) := hi_bits CapPoints.e94622579 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b352 : blockOK 1024 94622579 94714983 = true := by
  have ha : logLo 94622579 1024 = (188057761487193/10240000000000 : Rat) := lo_bits CapPoints.e94622579 (by decide +kernel)
  have hb : logHi 94714983 1024 = (1469363719049/80000000000 : Rat) := hi_bits CapPoints.e94714983 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b353 : blockOK 1024 94714983 94807478 = true := by
  have ha : logLo 94714983 1024 = (188071624430799/10240000000000 : Rat) := lo_bits CapPoints.e94714983 (by decide +kernel)
  have hb : logHi 94807478 1024 = (587767148469/32000000000 : Rat) := hi_bits CapPoints.e94807478 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b354 : blockOK 1024 94807478 94900063 = true := by
  have ha : logLo 94807478 1024 = (94039277951301/5120000000000 : Rat) := lo_bits CapPoints.e94807478 (by decide +kernel)
  have hb : logHi 94900063 1024 = (5740125091/312500000 : Rat) := hi_bits CapPoints.e94900063 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b355 : blockOK 1024 94900063 94992738 = true := by
  have ha : logLo 94900063 1024 = (37617097474881/2048000000000 : Rat) := lo_bits CapPoints.e94900063 (by decide +kernel)
  have hb : logHi 94992738 1024 = (1469580327543/80000000000 : Rat) := hi_bits CapPoints.e94992738 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b356 : blockOK 1024 94992738 95085504 = true := by
  have ha : logLo 94992738 1024 = (188099350318011/10240000000000 : Rat) := lo_bits CapPoints.e94992738 (by decide +kernel)
  have hb : logHi 95085504 1024 = (2939268959333/160000000000 : Rat) := hi_bits CapPoints.e95085504 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b357 : blockOK 1024 95085504 95178360 = true := by
  have ha : logLo 95085504 1024 = (94053140894907/5120000000000 : Rat) := lo_bits CapPoints.e95085504 (by decide +kernel)
  have hb : logHi 95178360 1024 = (2939485567827/160000000000 : Rat) := hi_bits CapPoints.e95178360 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b358 : blockOK 1024 95178360 95271307 = true := by
  have ha : logLo 95178360 1024 = (9406007236671/512000000000 : Rat) := lo_bits CapPoints.e95178360 (by decide +kernel)
  have hb : logHi 95271307 1024 = (1469796936037/80000000000 : Rat) := hi_bits CapPoints.e95271307 (by decide +kernel)
  have hd := mkBD_endpoints (x := 674) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100523394296) (cap := 1531081111778) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N674
namespace N675
def base : BD := ⟨675, (27242803/1048576 : Rat), (6810701/262144 : Rat), (8338560579009/1280000000000 : Rat), (8339427019/1280000000 : Rat), (0/1 : Rat), (0/1 : Rat), (44979066393719285124235439465819146772363739061212612478649241712605781968719597824529715842243722400722847904383837527322469136722956136324129923433236307239975506196878181540479901665085609287595219322652050242269406124133312020481917674694131099614888141469676203663164994800794054639383845639643/9105612661920589408337159584336276176605985500200709281081406374878381507378677408742333666091629191796294115627877851029778683930967152914318311113213281545411572979058546293443944475781905461634435266544893796927669409713408328661847517824092562256196563662596387195427294650357788200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1470879978507/80000000000 : Rat)
theorem core_eq : coreData 675 = base := by
  unfold coreData
  simp only [show 675 < NP by decide, ite_true, C675.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100580277922 + excess anchor 100580277922 ≤ 1531926767762 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1531926767762+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b359 : blockOK 1024 95271307 95364345 = true := by
  have ha : logLo 95271307 1024 = (188127076205223/10240000000000 : Rat) := lo_bits CapPoints.e95271307 (by decide +kernel)
  have hb : logHi 95364345 1024 = (367476310071/20000000000 : Rat) := hi_bits CapPoints.e95364345 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b360 : blockOK 1024 95364345 95457474 = true := by
  have ha : logLo 95364345 1024 = (188140939148829/10240000000000 : Rat) := lo_bits CapPoints.e95364345 (by decide +kernel)
  have hb : logHi 95457474 1024 = (587983756963/32000000000 : Rat) := hi_bits CapPoints.e95457474 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b361 : blockOK 1024 95457474 95550694 = true := by
  have ha : logLo 95457474 1024 = (23518483827579/1280000000000 : Rat) := lo_bits CapPoints.e95457474 (by decide +kernel)
  have hb : logHi 95550694 1024 = (1470013544531/80000000000 : Rat) := hi_bits CapPoints.e95550694 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b362 : blockOK 1024 95550694 95644005 = true := by
  have ha : logLo 95550694 1024 = (37630960418487/2048000000000 : Rat) := lo_bits CapPoints.e95550694 (by decide +kernel)
  have hb : logHi 95644005 1024 = (735060924389/40000000000 : Rat) := hi_bits CapPoints.e95644005 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b363 : blockOK 1024 95644005 95737407 = true := by
  have ha : logLo 95644005 1024 = (188168665036041/10240000000000 : Rat) := lo_bits CapPoints.e95644005 (by decide +kernel)
  have hb : logHi 95737407 1024 = (2940352001803/160000000000 : Rat) := hi_bits CapPoints.e95737407 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b364 : blockOK 1024 95737407 95830900 = true := by
  have ha : logLo 95737407 1024 = (47043899126961/2560000000000 : Rat) := lo_bits CapPoints.e95737407 (by decide +kernel)
  have hb : logHi 95830900 1024 = (2940568610297/160000000000 : Rat) := hi_bits CapPoints.e95830900 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b365 : blockOK 1024 95830900 95924484 = true := by
  have ha : logLo 95830900 1024 = (3763789189029/204800000000 : Rat) := lo_bits CapPoints.e95830900 (by decide +kernel)
  have hb : logHi 95924484 1024 = (183792307159/10000000000 : Rat) := hi_bits CapPoints.e95924484 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b366 : blockOK 1024 95924484 96018160 = true := by
  have ha : logLo 95924484 1024 = (188196390923253/10240000000000 : Rat) := lo_bits CapPoints.e95924484 (by decide +kernel)
  have hb : logHi 96018160 1024 = (1470446761519/80000000000 : Rat) := hi_bits CapPoints.e96018160 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b367 : blockOK 1024 96018160 96111927 = true := by
  have ha : logLo 96018160 1024 = (188210253866859/10240000000000 : Rat) := lo_bits CapPoints.e96018160 (by decide +kernel)
  have hb : logHi 96111927 1024 = (588200365457/32000000000 : Rat) := hi_bits CapPoints.e96111927 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b368 : blockOK 1024 96111927 96205786 = true := by
  have ha : logLo 96111927 1024 = (94108592669331/5120000000000 : Rat) := lo_bits CapPoints.e96111927 (by decide +kernel)
  have hb : logHi 96205786 1024 = (2941218435779/160000000000 : Rat) := hi_bits CapPoints.e96205786 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b369 : blockOK 1024 96205786 96299736 = true := by
  have ha : logLo 96205786 1024 = (47057762070567/2560000000000 : Rat) := lo_bits CapPoints.e96205786 (by decide +kernel)
  have hb : logHi 96299736 1024 = (1470663370013/80000000000 : Rat) := hi_bits CapPoints.e96299736 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b370 : blockOK 1024 96299736 96393778 = true := by
  have ha : logLo 96299736 1024 = (188237979754071/10240000000000 : Rat) := lo_bits CapPoints.e96299736 (by decide +kernel)
  have hb : logHi 96393778 1024 = (2941435044273/160000000000 : Rat) := hi_bits CapPoints.e96393778 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b371 : blockOK 1024 96393778 96487912 = true := by
  have ha : logLo 96393778 1024 = (94122455612937/5120000000000 : Rat) := lo_bits CapPoints.e96393778 (by decide +kernel)
  have hb : logHi 96487912 1024 = (2941651652767/160000000000 : Rat) := hi_bits CapPoints.e96487912 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b372 : blockOK 1024 96487912 96582138 = true := by
  have ha : logLo 96487912 1024 = (4706469354237/256000000000 : Rat) := lo_bits CapPoints.e96487912 (by decide +kernel)
  have hb : logHi 96582138 1024 = (1470879978507/80000000000 : Rat) := hi_bits CapPoints.e96582138 (by decide +kernel)
  have hd := mkBD_endpoints (x := 675) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100580277922) (cap := 1531926767762) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N675
namespace N676
def base : BD := ⟨676, (26/1 : Rat), (27262977/1048576 : Rat), (33361173787839/5120000000000 : Rat), (1042644985869/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2879527909908820558053781607959514321772742319647500458838081326170209381088975995002515151965216615704123341061342746231964778417964435417501247034282348317165258335253826070974312035705665901738680786912172737679454970220831934454942189610034778480658424241751355551008923317654683527893738620607377/582759210362917722133578213397521675302783072012845393989210007992216416472235354159509354629864268274962823400184182465905835771581897786516371911245650018906340670659746962780412446450041949544603857058873203003370842221658133034358241140741923984396580074406168780507346857622898444800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2944034346201/160000000000 : Rat)
theorem core_eq : coreData 676 = base := by
  unfold coreData
  simp only [show 676 < NP by decide, ite_true, C676.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100637151701 + excess anchor 100637151701 ≤ 1532772166209 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1532772166209+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b373 : blockOK 1024 96582138 96676456 = true := by
  have ha : logLo 96582138 1024 = (188265705641283/10240000000000 : Rat) := lo_bits CapPoints.e96582138 (by decide +kernel)
  have hb : logHi 96676456 1024 = (735494141377/40000000000 : Rat) := hi_bits CapPoints.e96676456 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b374 : blockOK 1024 96676456 96770866 = true := by
  have ha : logLo 96676456 1024 = (188279568584889/10240000000000 : Rat) := lo_bits CapPoints.e96676456 (by decide +kernel)
  have hb : logHi 96770866 1024 = (588416973951/32000000000 : Rat) := hi_bits CapPoints.e96770866 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b375 : blockOK 1024 96770866 96865368 = true := by
  have ha : logLo 96770866 1024 = (47071625014173/2560000000000 : Rat) := lo_bits CapPoints.e96770866 (by decide +kernel)
  have hb : logHi 96865368 1024 = (2942301478249/160000000000 : Rat) := hi_bits CapPoints.e96865368 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b376 : blockOK 1024 96865368 96959963 = true := by
  have ha : logLo 96865368 1024 = (94150181500149/5120000000000 : Rat) := lo_bits CapPoints.e96865368 (by decide +kernel)
  have hb : logHi 96959963 1024 = (91950305703/5000000000 : Rat) := hi_bits CapPoints.e96959963 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b377 : blockOK 1024 96959963 97054650 = true := by
  have ha : logLo 96959963 1024 = (188307294472101/10240000000000 : Rat) := lo_bits CapPoints.e96959963 (by decide +kernel)
  have hb : logHi 97054650 1024 = (294262639099/16000000000 : Rat) := hi_bits CapPoints.e97054650 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b378 : blockOK 1024 97054650 97149429 = true := by
  have ha : logLo 97054650 1024 = (188321157415707/10240000000000 : Rat) := lo_bits CapPoints.e97054650 (by decide +kernel)
  have hb : logHi 97149429 1024 = (2942734695237/160000000000 : Rat) := hi_bits CapPoints.e97149429 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b379 : blockOK 1024 97149429 97244301 = true := by
  have ha : logLo 97149429 1024 = (18832808888751/1024000000000 : Rat) := lo_bits CapPoints.e97149429 (by decide +kernel)
  have hb : logHi 97244301 1024 = (735710749871/40000000000 : Rat) := hi_bits CapPoints.e97244301 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b380 : blockOK 1024 97244301 97339266 = true := by
  have ha : logLo 97244301 1024 = (188335020359313/10240000000000 : Rat) := lo_bits CapPoints.e97244301 (by decide +kernel)
  have hb : logHi 97339266 1024 = (1471529803989/80000000000 : Rat) := hi_bits CapPoints.e97339266 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b381 : blockOK 1024 97339266 97434323 = true := by
  have ha : logLo 97339266 1024 = (188348883302919/10240000000000 : Rat) := lo_bits CapPoints.e97339266 (by decide +kernel)
  have hb : logHi 97434323 1024 = (117726716489/6400000000 : Rat) := hi_bits CapPoints.e97434323 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b382 : blockOK 1024 97434323 97529473 = true := by
  have ha : logLo 97434323 1024 = (94177907387361/5120000000000 : Rat) := lo_bits CapPoints.e97434323 (by decide +kernel)
  have hb : logHi 97529473 1024 = (2943384520719/160000000000 : Rat) := hi_bits CapPoints.e97529473 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b383 : blockOK 1024 97529473 97624716 = true := by
  have ha : logLo 97529473 1024 = (23546209714791/1280000000000 : Rat) := lo_bits CapPoints.e97529473 (by decide +kernel)
  have hb : logHi 97624716 1024 = (1471746412483/80000000000 : Rat) := hi_bits CapPoints.e97624716 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b384 : blockOK 1024 97624716 97720052 = true := by
  have ha : logLo 97624716 1024 = (188376609190131/10240000000000 : Rat) := lo_bits CapPoints.e97624716 (by decide +kernel)
  have hb : logHi 97720052 1024 = (147185471673/8000000000 : Rat) := hi_bits CapPoints.e97720052 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b385 : blockOK 1024 97720052 97815481 = true := by
  have ha : logLo 97720052 1024 = (188390472133737/10240000000000 : Rat) := lo_bits CapPoints.e97720052 (by decide +kernel)
  have hb : logHi 97815481 1024 = (2943817737707/160000000000 : Rat) := hi_bits CapPoints.e97815481 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b386 : blockOK 1024 97815481 97911003 = true := by
  have ha : logLo 97815481 1024 = (9419870180277/512000000000 : Rat) := lo_bits CapPoints.e97815481 (by decide +kernel)
  have hb : logHi 97911003 1024 = (2944034346201/160000000000 : Rat) := hi_bits CapPoints.e97911003 (by decide +kernel)
  have hd := mkBD_endpoints (x := 676) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100637151701) (cap := 1532772166209) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N676
end W03Uniform.Budgets
