import BudgetBridge
import WeightData
import RemainderBits
import Ces663
import Ces664
import Ces665
import Ces666
import Ces667
import Ces668
import Ces669
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N663
def base : BD := ⟨663, (26999559/1048576 : Rat), (3374945/131072 : Rat), (66521334893391/10240000000000 : Rat), (519752081353/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1065426895907834983840672895875502084473540964948296122148906385936717571414180814428479848047548807495608022928839228111969265216547774490662764291497247298036894003978274898652815609616136279901000980860052878861870998970617996395784264146791390811058530101588481143191993776069125246134350254931/216478161353238381178892352673670756056011542352468571318428680532026900621186981485701840501435463697980246433946575953159671534762963516536542314727210259623454929665582081270584118294963577096806781968377861442559748224984447635348529398492542341900661246064698655463353216056054400000000000000 : Rat)⟩
def anchor := endpoints base 0 (72888758231/4000000000 : Rat)
theorem core_eq : coreData 663 = base := by
  unfold coreData
  simp only [show 663 < NP by decide, ite_true, C663.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99851545800 + excess anchor 99851545800 ≤ 1521249666968 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1521249666968+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b191 : blockOK 1024 80862263 80941230 = true := by
  have ha : logLo 80862263 1024 = (186449660028897/10240000000000 : Rat) := lo_bits CapPoints.e80862263 (by decide +kernel)
  have hb : logHi 80941230 1024 = (2913492548547/160000000000 : Rat) := hi_bits CapPoints.e80941230 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b192 : blockOK 1024 80941230 81020274 = true := by
  have ha : logLo 80941230 1024 = (1864565915007/102400000000 : Rat) := lo_bits CapPoints.e80941230 (by decide +kernel)
  have hb : logHi 81020274 1024 = (2913709157041/160000000000 : Rat) := hi_bits CapPoints.e81020274 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b193 : blockOK 1024 81020274 81099395 = true := by
  have ha : logLo 81020274 1024 = (93235227222153/5120000000000 : Rat) := lo_bits CapPoints.e81020274 (by decide +kernel)
  have hb : logHi 81099395 1024 = (364227182661/20000000000 : Rat) := hi_bits CapPoints.e81099395 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b194 : blockOK 1024 81099395 81178593 = true := by
  have ha : logLo 81099395 1024 = (186477385916109/10240000000000 : Rat) := lo_bits CapPoints.e81099395 (by decide +kernel)
  have hb : logHi 81178593 1024 = (1457017034891/80000000000 : Rat) := hi_bits CapPoints.e81178593 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b195 : blockOK 1024 81178593 81257868 = true := by
  have ha : logLo 81178593 1024 = (37298249771943/2048000000000 : Rat) := lo_bits CapPoints.e81178593 (by decide +kernel)
  have hb : logHi 81257868 1024 = (2914142374029/160000000000 : Rat) := hi_bits CapPoints.e81257868 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b196 : blockOK 1024 81257868 81337221 = true := by
  have ha : logLo 81257868 1024 = (93249090165759/5120000000000 : Rat) := lo_bits CapPoints.e81257868 (by decide +kernel)
  have hb : logHi 81337221 1024 = (2914358982523/160000000000 : Rat) := hi_bits CapPoints.e81337221 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b197 : blockOK 1024 81337221 81416651 = true := by
  have ha : logLo 81337221 1024 = (46628010818781/2560000000000 : Rat) := lo_bits CapPoints.e81337221 (by decide +kernel)
  have hb : logHi 81416651 1024 = (291446728677/16000000000 : Rat) := hi_bits CapPoints.e81416651 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b198 : blockOK 1024 81416651 81496159 = true := by
  have ha : logLo 81416651 1024 = (186518974746927/10240000000000 : Rat) := lo_bits CapPoints.e81416651 (by decide +kernel)
  have hb : logHi 81496159 1024 = (2914575591017/160000000000 : Rat) := hi_bits CapPoints.e81496159 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b199 : blockOK 1024 81496159 81575745 = true := by
  have ha : logLo 81496159 1024 = (18652590621873/1024000000000 : Rat) := lo_bits CapPoints.e81496159 (by decide +kernel)
  have hb : logHi 81575745 1024 = (2914792199511/160000000000 : Rat) := hi_bits CapPoints.e81575745 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b200 : blockOK 1024 81575745 81655408 = true := by
  have ha : logLo 81575745 1024 = (5829367786323/320000000000 : Rat) := lo_bits CapPoints.e81575745 (by decide +kernel)
  have hb : logHi 81655408 1024 = (1457450251879/80000000000 : Rat) := hi_bits CapPoints.e81655408 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b201 : blockOK 1024 81655408 81735149 = true := by
  have ha : logLo 81655408 1024 = (186546700634139/10240000000000 : Rat) := lo_bits CapPoints.e81655408 (by decide +kernel)
  have hb : logHi 81735149 1024 = (728779278063/40000000000 : Rat) := hi_bits CapPoints.e81735149 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b202 : blockOK 1024 81735149 81814968 = true := by
  have ha : logLo 81735149 1024 = (37312112715549/2048000000000 : Rat) := lo_bits CapPoints.e81735149 (by decide +kernel)
  have hb : logHi 81814968 1024 = (2915225416499/160000000000 : Rat) := hi_bits CapPoints.e81814968 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b203 : blockOK 1024 81814968 81894865 = true := by
  have ha : logLo 81814968 1024 = (46641873762387/2560000000000 : Rat) := lo_bits CapPoints.e81814968 (by decide +kernel)
  have hb : logHi 81894865 1024 = (2915442024993/160000000000 : Rat) := hi_bits CapPoints.e81894865 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b204 : blockOK 1024 81894865 81974840 = true := by
  have ha : logLo 81894865 1024 = (93290678996577/5120000000000 : Rat) := lo_bits CapPoints.e81894865 (by decide +kernel)
  have hb : logHi 81974840 1024 = (72888758231/4000000000 : Rat) := hi_bits CapPoints.e81974840 (by decide +kernel)
  have hd := mkBD_endpoints (x := 663) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99851545800) (cap := 1521249666968) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N663
namespace N664
def base : BD := ⟨664, (27019913/1048576 : Rat), (13509957/524288 : Rat), (20794415409/3200000000 : Rat), (1039829075447/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (17052124303521165960706671098311831239282779092762550428333636003974627393277236148726157608962449964650358297959965987066854302646941060582607998347859592357916273805807409382402550692408572275659541452609551381053956495155642349422891775628656576729233871158071784675506720951584714653635265542021/3463650581651814098862277642778732096896184677639497141094858888512430409938991703771229448022967419167683942943145215250554744556207416264584677035635364153975278874649313300329345892719417233548908511494045783080955971599751162165576470375880677470410579937035178487413651456896870400000000000000 : Rat)⟩
def anchor := endpoints base 0 (145885820709/8000000000 : Rat)
theorem core_eq : coreData 664 = base := by
  unfold coreData
  simp only [show 664 < NP by decide, ite_true, C664.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99923671485 + excess anchor 99923671485 ≤ 1522268497093 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1522268497093+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b205 : blockOK 1024 81974840 82054893 = true := by
  have ha : logLo 81974840 1024 = (186588289464957/10240000000000 : Rat) := lo_bits CapPoints.e81974840 (by decide +kernel)
  have hb : logHi 82054893 1024 = (1457883468867/80000000000 : Rat) := hi_bits CapPoints.e82054893 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b206 : blockOK 1024 82054893 82135024 = true := by
  have ha : logLo 82054893 1024 = (186602152408563/10240000000000 : Rat) := lo_bits CapPoints.e82054893 (by decide +kernel)
  have hb : logHi 82135024 1024 = (2915875241981/160000000000 : Rat) := hi_bits CapPoints.e82135024 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b207 : blockOK 1024 82135024 82215233 = true := by
  have ha : logLo 82135024 1024 = (93304541940183/5120000000000 : Rat) := lo_bits CapPoints.e82135024 (by decide +kernel)
  have hb : logHi 82215233 1024 = (728995886557/40000000000 : Rat) := hi_bits CapPoints.e82215233 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b208 : blockOK 1024 82215233 82295521 = true := by
  have ha : logLo 82215233 1024 = (186616015352169/10240000000000 : Rat) := lo_bits CapPoints.e82215233 (by decide +kernel)
  have hb : logHi 82295521 1024 = (1458100077361/80000000000 : Rat) := hi_bits CapPoints.e82295521 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b209 : blockOK 1024 82295521 82375887 = true := by
  have ha : logLo 82295521 1024 = (7465195131831/409600000000 : Rat) := lo_bits CapPoints.e82295521 (by decide +kernel)
  have hb : logHi 82375887 1024 = (2916308458969/160000000000 : Rat) := hi_bits CapPoints.e82375887 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b210 : blockOK 1024 82375887 82456332 = true := by
  have ha : logLo 82375887 1024 = (93318404883789/5120000000000 : Rat) := lo_bits CapPoints.e82375887 (by decide +kernel)
  have hb : logHi 82456332 1024 = (2916525067463/160000000000 : Rat) := hi_bits CapPoints.e82456332 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b211 : blockOK 1024 82456332 82536855 = true := by
  have ha : logLo 82456332 1024 = (11665667044449/640000000000 : Rat) := lo_bits CapPoints.e82456332 (by decide +kernel)
  have hb : logHi 82536855 1024 = (291663337171/16000000000 : Rat) := hi_bits CapPoints.e82536855 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b212 : blockOK 1024 82536855 82617457 = true := by
  have ha : logLo 82536855 1024 = (186657604182987/10240000000000 : Rat) := lo_bits CapPoints.e82536855 (by decide +kernel)
  have hb : logHi 82617457 1024 = (729212495051/40000000000 : Rat) := hi_bits CapPoints.e82617457 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b213 : blockOK 1024 82617457 82698138 = true := by
  have ha : logLo 82617457 1024 = (186671467126593/10240000000000 : Rat) := lo_bits CapPoints.e82617457 (by decide +kernel)
  have hb : logHi 82698138 1024 = (2916958284451/160000000000 : Rat) := hi_bits CapPoints.e82698138 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b214 : blockOK 1024 82698138 82778897 = true := by
  have ha : logLo 82698138 1024 = (46669599649599/2560000000000 : Rat) := lo_bits CapPoints.e82698138 (by decide +kernel)
  have hb : logHi 82778897 1024 = (583434978589/32000000000 : Rat) := hi_bits CapPoints.e82778897 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b215 : blockOK 1024 82778897 82859735 = true := by
  have ha : logLo 82778897 1024 = (93346130771001/5120000000000 : Rat) := lo_bits CapPoints.e82778897 (by decide +kernel)
  have hb : logHi 82859735 1024 = (364660399649/20000000000 : Rat) := hi_bits CapPoints.e82859735 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b216 : blockOK 1024 82859735 82940652 = true := by
  have ha : logLo 82859735 1024 = (37339838602761/2048000000000 : Rat) := lo_bits CapPoints.e82859735 (by decide +kernel)
  have hb : logHi 82940652 1024 = (2917391501439/160000000000 : Rat) := hi_bits CapPoints.e82940652 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b217 : blockOK 1024 82940652 83021648 = true := by
  have ha : logLo 82940652 1024 = (23338265560701/1280000000000 : Rat) := lo_bits CapPoints.e82940652 (by decide +kernel)
  have hb : logHi 83021648 1024 = (2917608109933/160000000000 : Rat) := hi_bits CapPoints.e83021648 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b218 : blockOK 1024 83021648 83102723 = true := by
  have ha : logLo 83021648 1024 = (93359993714607/5120000000000 : Rat) := lo_bits CapPoints.e83021648 (by decide +kernel)
  have hb : logHi 83102723 1024 = (145885820709/8000000000 : Rat) := hi_bits CapPoints.e83102723 (by decide +kernel)
  have hd := mkBD_endpoints (x := 664) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99923671485) (cap := 1522268497093) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N664
namespace N665
def base : BD := ⟨665, (6760063/262144 : Rat), (27040253/1048576 : Rat), (33277996126203/5120000000000 : Rat), (1040045683941/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (533043823462678331167133512176258729965799251833512298170651770266052875033390015321946573149141720072474901901396066682942319008364611684997782810232835494066609023492044151077139066386776800981487436282990756347411967504059085256913571614929175759995944247193079045211102229659925772980941970653/108239080676619190589446176336835378028005771176234285659214340266013450310593490742850920250717731848990123216973287976579835767381481758268271157363605129811727464832791040635292059147481788548403390984188930721279874112492223817674264699246271170950330623032349327731676608028027200000000000000 : Rat)⟩
def anchor := endpoints base 0 (36498531239/2000000000 : Rat)
theorem core_eq : coreData 665 = base := by
  unfold coreData
  simp only [show 665 < NP by decide, ite_true, C665.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*99980661303 + excess anchor 99980661303 ≤ 1523116946378 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1523116946378+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b219 : blockOK 1024 83102723 83183878 = true := by
  have ha : logLo 83102723 1024 = (186726918901017/10240000000000 : Rat) := lo_bits CapPoints.e83102723 (by decide +kernel)
  have hb : logHi 83183878 1024 = (1458966511337/80000000000 : Rat) := hi_bits CapPoints.e83183878 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b220 : blockOK 1024 83183878 83265112 = true := by
  have ha : logLo 83183878 1024 = (186740781844623/10240000000000 : Rat) := lo_bits CapPoints.e83183878 (by decide +kernel)
  have hb : logHi 83265112 1024 = (2918041326921/160000000000 : Rat) := hi_bits CapPoints.e83265112 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b221 : blockOK 1024 83265112 83346425 = true := by
  have ha : logLo 83265112 1024 = (93373856658213/5120000000000 : Rat) := lo_bits CapPoints.e83265112 (by decide +kernel)
  have hb : logHi 83346425 1024 = (583651587083/32000000000 : Rat) := hi_bits CapPoints.e83346425 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b222 : blockOK 1024 83346425 83427817 = true := by
  have ha : logLo 83346425 1024 = (2918149629063/160000000000 : Rat) := lo_bits CapPoints.e83346425 (by decide +kernel)
  have hb : logHi 83427817 1024 = (1459183119831/80000000000 : Rat) := hi_bits CapPoints.e83427817 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b223 : blockOK 1024 83427817 83509289 = true := by
  have ha : logLo 83427817 1024 = (37353701546367/2048000000000 : Rat) := lo_bits CapPoints.e83427817 (by decide +kernel)
  have hb : logHi 83509289 1024 = (729645712039/40000000000 : Rat) := hi_bits CapPoints.e83509289 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b224 : blockOK 1024 83509289 83590841 = true := by
  have ha : logLo 83509289 1024 = (186782370675441/10240000000000 : Rat) := lo_bits CapPoints.e83509289 (by decide +kernel)
  have hb : logHi 83590841 1024 = (2918691152403/160000000000 : Rat) := hi_bits CapPoints.e83590841 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b225 : blockOK 1024 83590841 83672472 = true := by
  have ha : logLo 83590841 1024 = (46697325536811/2560000000000 : Rat) := lo_bits CapPoints.e83590841 (by decide +kernel)
  have hb : logHi 83672472 1024 = (58375989133/3200000000 : Rat) := hi_bits CapPoints.e83672472 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b226 : blockOK 1024 83672472 83754183 = true := by
  have ha : logLo 83672472 1024 = (186796233619047/10240000000000 : Rat) := lo_bits CapPoints.e83672472 (by decide +kernel)
  have hb : logHi 83754183 1024 = (364877008143/20000000000 : Rat) := hi_bits CapPoints.e83754183 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b227 : blockOK 1024 83754183 83835974 = true := by
  have ha : logLo 83754183 1024 = (186810096562653/10240000000000 : Rat) := lo_bits CapPoints.e83754183 (by decide +kernel)
  have hb : logHi 83835974 1024 = (2919124369391/160000000000 : Rat) := hi_bits CapPoints.e83835974 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b228 : blockOK 1024 83835974 83917845 = true := by
  have ha : logLo 83835974 1024 = (23352128504307/1280000000000 : Rat) := lo_bits CapPoints.e83835974 (by decide +kernel)
  have hb : logHi 83917845 1024 = (583868195577/32000000000 : Rat) := hi_bits CapPoints.e83917845 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b229 : blockOK 1024 83917845 83999796 = true := by
  have ha : logLo 83917845 1024 = (93415445489031/5120000000000 : Rat) := lo_bits CapPoints.e83917845 (by decide +kernel)
  have hb : logHi 83999796 1024 = (729862320533/40000000000 : Rat) := hi_bits CapPoints.e83999796 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b230 : blockOK 1024 83999796 84081827 = true := by
  have ha : logLo 83999796 1024 = (37367564489973/2048000000000 : Rat) := lo_bits CapPoints.e83999796 (by decide +kernel)
  have hb : logHi 84081827 1024 = (1459832945313/80000000000 : Rat) := hi_bits CapPoints.e84081827 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b231 : blockOK 1024 84081827 84163938 = true := by
  have ha : logLo 84081827 1024 = (186851685393471/10240000000000 : Rat) := lo_bits CapPoints.e84081827 (by decide +kernel)
  have hb : logHi 84163938 1024 = (2919774194873/160000000000 : Rat) := hi_bits CapPoints.e84163938 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b232 : blockOK 1024 84163938 84246129 = true := by
  have ha : logLo 84163938 1024 = (93429308432637/5120000000000 : Rat) := lo_bits CapPoints.e84163938 (by decide +kernel)
  have hb : logHi 84246129 1024 = (36498531239/2000000000 : Rat) := hi_bits CapPoints.e84246129 (by decide +kernel)
  have hd := mkBD_endpoints (x := 665) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 99980661303) (cap := 1523116946378) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N665
namespace N666
def base : BD := ⟨666, (27060575/1048576 : Rat), (845643/32768 : Rat), (16642463799003/2560000000000 : Rat), (208052458487/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (115288273973637849774409267398572717357161054707815416014623458281430664843407538443996809318200682064733929014264255971650371723464298850404329249863350268868379943113031402077020381925796695263515235813563676579884204043801316335092945671150452006708222716414838275501664314812862088792052937577/23403044470620365532853227316072514168217464038104710412803100598056962229317511511967766540695725805187053668534764967909153679433833893679626196186725433472805938342225089867090174950806873199654787239824633669465918727025345690307949124161355928854125540115102557347389536870924800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2922156888307/160000000000 : Rat)
theorem core_eq : coreData 666 = base := by
  unfold coreData
  simp only [show 666 < NP by decide, ite_true, C666.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100037638688 + excess anchor 100037638688 ≤ 1523965088943 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1523965088943+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b233 : blockOK 1024 84246129 84328400 = true := by
  have ha : logLo 84246129 1024 = (186865548337077/10240000000000 : Rat) := lo_bits CapPoints.e84246129 (by decide +kernel)
  have hb : logHi 84328400 1024 = (1460049553807/80000000000 : Rat) := hi_bits CapPoints.e84328400 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b234 : blockOK 1024 84328400 84410751 = true := by
  have ha : logLo 84328400 1024 = (186879411280683/10240000000000 : Rat) := lo_bits CapPoints.e84328400 (by decide +kernel)
  have hb : logHi 84410751 1024 = (2920207411861/160000000000 : Rat) := hi_bits CapPoints.e84410751 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b235 : blockOK 1024 84410751 84493183 = true := by
  have ha : logLo 84410751 1024 = (93443171376243/5120000000000 : Rat) := lo_bits CapPoints.e84410751 (by decide +kernel)
  have hb : logHi 84493183 1024 = (584084804071/32000000000 : Rat) := hi_bits CapPoints.e84493183 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b236 : blockOK 1024 84493183 84575695 = true := by
  have ha : logLo 84493183 1024 = (46725051424023/2560000000000 : Rat) := lo_bits CapPoints.e84493183 (by decide +kernel)
  have hb : logHi 84575695 1024 = (1460266162301/80000000000 : Rat) := hi_bits CapPoints.e84575695 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b237 : blockOK 1024 84575695 84658288 = true := by
  have ha : logLo 84575695 1024 = (37381427433579/2048000000000 : Rat) := lo_bits CapPoints.e84575695 (by decide +kernel)
  have hb : logHi 84658288 1024 = (365093616637/20000000000 : Rat) := hi_bits CapPoints.e84658288 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b238 : blockOK 1024 84658288 84740962 = true := by
  have ha : logLo 84658288 1024 = (186921000111501/10240000000000 : Rat) := lo_bits CapPoints.e84658288 (by decide +kernel)
  have hb : logHi 84740962 1024 = (2920857237343/160000000000 : Rat) := hi_bits CapPoints.e84740962 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b239 : blockOK 1024 84740962 84823716 = true := by
  have ha : logLo 84740962 1024 = (23365991447913/1280000000000 : Rat) := lo_bits CapPoints.e84740962 (by decide +kernel)
  have hb : logHi 84823716 1024 = (2921073845837/160000000000 : Rat) := hi_bits CapPoints.e84823716 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b240 : blockOK 1024 84823716 84906551 = true := by
  have ha : logLo 84823716 1024 = (18694179452691/1024000000000 : Rat) := lo_bits CapPoints.e84823716 (by decide +kernel)
  have hb : logHi 84906551 1024 = (730295537521/40000000000 : Rat) := hi_bits CapPoints.e84906551 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b241 : blockOK 1024 84906551 84989467 = true := by
  have ha : logLo 84906551 1024 = (186948725998713/10240000000000 : Rat) := lo_bits CapPoints.e84906551 (by decide +kernel)
  have hb : logHi 84989467 1024 = (2921290454331/160000000000 : Rat) := hi_bits CapPoints.e84989467 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b242 : blockOK 1024 84989467 85072464 = true := by
  have ha : logLo 84989467 1024 = (46738914367629/2560000000000 : Rat) := lo_bits CapPoints.e84989467 (by decide +kernel)
  have hb : logHi 85072464 1024 = (116860282513/6400000000 : Rat) := hi_bits CapPoints.e85072464 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b243 : blockOK 1024 85072464 85155542 = true := by
  have ha : logLo 85072464 1024 = (93484760207061/5120000000000 : Rat) := lo_bits CapPoints.e85072464 (by decide +kernel)
  have hb : logHi 85155542 1024 = (91300480221/5000000000 : Rat) := hi_bits CapPoints.e85155542 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b244 : blockOK 1024 85155542 85238701 = true := by
  have ha : logLo 85155542 1024 = (7479058075437/409600000000 : Rat) := lo_bits CapPoints.e85155542 (by decide +kernel)
  have hb : logHi 85238701 1024 = (1460915987783/80000000000 : Rat) := hi_bits CapPoints.e85238701 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b245 : blockOK 1024 85238701 85321941 = true := by
  have ha : logLo 85238701 1024 = (186990314829531/10240000000000 : Rat) := lo_bits CapPoints.e85238701 (by decide +kernel)
  have hb : logHi 85321941 1024 = (2921940279813/160000000000 : Rat) := hi_bits CapPoints.e85321941 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b246 : blockOK 1024 85321941 85405263 = true := by
  have ha : logLo 85321941 1024 = (93498623150667/5120000000000 : Rat) := lo_bits CapPoints.e85321941 (by decide +kernel)
  have hb : logHi 85405263 1024 = (2922156888307/160000000000 : Rat) := hi_bits CapPoints.e85405263 (by decide +kernel)
  have hd := mkBD_endpoints (x := 666) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100037638688) (cap := 1523965088943) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N666
namespace N667
def base : BD := ⟨667, (27080883/1048576 : Rat), (6770221/262144 : Rat), (33291859069809/5120000000000 : Rat), (1040478900929/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1066744435418035632111257889690240389359922563892687232607509407843563564829408636867010112925325511279153103232223581916628104533251413185584242203833084641107525154199761895139989756241870970069554617994813123236424829450191057230862268915125810215678270225158061862556581795144786383721486391181/216478161353238381178892352673670756056011542352468571318428680532026900621186981485701840501435463697980246433946575953159671534762963516536542314727210259623454929665582081270584118294963577096806781968377861442559748224984447635348529398492542341900661246064698655463353216056054400000000000000 : Rat)⟩
def anchor := endpoints base 0 (2924322973247/160000000000 : Rat)
theorem core_eq : coreData 667 = base := by
  unfold coreData
  simp only [show 667 < NP by decide, ite_true, C667.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100094604946 + excess anchor 100094604946 ≤ 1524812949635 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1524812949635+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b247 : blockOK 1024 85405263 85488666 = true := by
  have ha : logLo 85405263 1024 = (9350555462247/512000000000 : Rat) := lo_bits CapPoints.e85405263 (by decide +kernel)
  have hb : logHi 85488666 1024 = (1461132596277/80000000000 : Rat) := hi_bits CapPoints.e85488666 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b248 : blockOK 1024 85488666 85572151 = true := by
  have ha : logLo 85488666 1024 = (187018040716743/10240000000000 : Rat) := lo_bits CapPoints.e85488666 (by decide +kernel)
  have hb : logHi 85572151 1024 = (365310225131/20000000000 : Rat) := hi_bits CapPoints.e85572151 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b249 : blockOK 1024 85572151 85655717 = true := by
  have ha : logLo 85572151 1024 = (187031903660349/10240000000000 : Rat) := lo_bits CapPoints.e85572151 (by decide +kernel)
  have hb : logHi 85655717 1024 = (584518021059/32000000000 : Rat) := hi_bits CapPoints.e85655717 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b250 : blockOK 1024 85655717 85739365 = true := by
  have ha : logLo 85655717 1024 = (23379854391519/1280000000000 : Rat) := lo_bits CapPoints.e85655717 (by decide +kernel)
  have hb : logHi 85739365 1024 = (1461349204771/80000000000 : Rat) := hi_bits CapPoints.e85739365 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b251 : blockOK 1024 85739365 85823094 = true := by
  have ha : logLo 85739365 1024 = (37409153320791/2048000000000 : Rat) := lo_bits CapPoints.e85739365 (by decide +kernel)
  have hb : logHi 85823094 1024 = (730728754509/40000000000 : Rat) := hi_bits CapPoints.e85823094 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b252 : blockOK 1024 85823094 85906905 = true := by
  have ha : logLo 85823094 1024 = (187059629547561/10240000000000 : Rat) := lo_bits CapPoints.e85823094 (by decide +kernel)
  have hb : logHi 85906905 1024 = (2923023322283/160000000000 : Rat) := hi_bits CapPoints.e85906905 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b253 : blockOK 1024 85906905 85990798 = true := by
  have ha : logLo 85906905 1024 = (46766640254841/2560000000000 : Rat) := lo_bits CapPoints.e85906905 (by decide +kernel)
  have hb : logHi 85990798 1024 = (2923239930777/160000000000 : Rat) := hi_bits CapPoints.e85990798 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b254 : blockOK 1024 85990798 86074773 = true := by
  have ha : logLo 85990798 1024 = (18708042396297/1024000000000 : Rat) := lo_bits CapPoints.e85990798 (by decide +kernel)
  have hb : logHi 86074773 1024 = (182709264689/10000000000 : Rat) := hi_bits CapPoints.e86074773 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b255 : blockOK 1024 86074773 86158830 = true := by
  have ha : logLo 86074773 1024 = (187087355434773/10240000000000 : Rat) := lo_bits CapPoints.e86074773 (by decide +kernel)
  have hb : logHi 86158830 1024 = (1461782421759/80000000000 : Rat) := hi_bits CapPoints.e86158830 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b256 : blockOK 1024 86158830 86242969 = true := by
  have ha : logLo 86158830 1024 = (187101218378379/10240000000000 : Rat) := lo_bits CapPoints.e86158830 (by decide +kernel)
  have hb : logHi 86242969 1024 = (584734629553/32000000000 : Rat) := hi_bits CapPoints.e86242969 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b257 : blockOK 1024 86242969 86327190 = true := by
  have ha : logLo 86242969 1024 = (93554074925091/5120000000000 : Rat) := lo_bits CapPoints.e86242969 (by decide +kernel)
  have hb : logHi 86327190 1024 = (2923889756259/160000000000 : Rat) := hi_bits CapPoints.e86327190 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b258 : blockOK 1024 86327190 86411493 = true := by
  have ha : logLo 86327190 1024 = (46780503198447/2560000000000 : Rat) := lo_bits CapPoints.e86327190 (by decide +kernel)
  have hb : logHi 86411493 1024 = (1461999030253/80000000000 : Rat) := hi_bits CapPoints.e86411493 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b259 : blockOK 1024 86411493 86495879 = true := by
  have ha : logLo 86411493 1024 = (187128944265591/10240000000000 : Rat) := lo_bits CapPoints.e86411493 (by decide +kernel)
  have hb : logHi 86495879 1024 = (2924106364753/160000000000 : Rat) := hi_bits CapPoints.e86495879 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b260 : blockOK 1024 86495879 86580347 = true := by
  have ha : logLo 86495879 1024 = (93567937868697/5120000000000 : Rat) := lo_bits CapPoints.e86495879 (by decide +kernel)
  have hb : logHi 86580347 1024 = (2924322973247/160000000000 : Rat) := hi_bits CapPoints.e86580347 (by decide +kernel)
  have hd := mkBD_endpoints (x := 667) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100094604946) (cap := 1524812949635) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N667
namespace N668
def base : BD := ⟨668, (3387647/131072 : Rat), (27101177/1048576 : Rat), (8324697635403/1280000000000 : Rat), (1040695509423/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (8536570838719324068277481832788903642243664942579016741800356111623475266043341089776636489073160840558046347537859992376404508322821223013814476121319348261961484025804220546362422418835752489843116768570319482958252496703195940881798502103658338208249178872901117705658408422976145363844559567573/1731825290825907049431138821389366048448092338819748570547429444256215204969495851885614724011483709583841971471572607625277372278103708132292338517817682076987639437324656650164672946359708616774454255747022891540477985799875581082788235187940338735205289968517589243706825728448435200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2926489058187/160000000000 : Rat)
theorem core_eq : coreData 668 = base := by
  unfold coreData
  simp only [show 668 < NP by decide, ite_true, C668.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100151560074 + excess anchor 100151560074 ≤ 1525660528386 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1525660528386+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b261 : blockOK 1024 86580347 86664898 = true := by
  have ha : logLo 86580347 1024 = (187149738681/10240000000 : Rat) := lo_bits CapPoints.e86580347 (by decide +kernel)
  have hb : logHi 86664898 1024 = (1462215638747/80000000000 : Rat) := hi_bits CapPoints.e86664898 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b262 : blockOK 1024 86664898 86749531 = true := by
  have ha : logLo 86664898 1024 = (187156670152803/10240000000000 : Rat) := lo_bits CapPoints.e86664898 (by decide +kernel)
  have hb : logHi 86749531 1024 = (731161971497/40000000000 : Rat) := hi_bits CapPoints.e86749531 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b263 : blockOK 1024 86749531 86834247 = true := by
  have ha : logLo 86749531 1024 = (187170533096409/10240000000000 : Rat) := lo_bits CapPoints.e86749531 (by decide +kernel)
  have hb : logHi 86834247 1024 = (584951238047/32000000000 : Rat) := hi_bits CapPoints.e86834247 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b264 : blockOK 1024 86834247 86919046 = true := by
  have ha : logLo 86834247 1024 = (46794366142053/2560000000000 : Rat) := lo_bits CapPoints.e86834247 (by decide +kernel)
  have hb : logHi 86919046 1024 = (2924972798729/160000000000 : Rat) := hi_bits CapPoints.e86919046 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b265 : blockOK 1024 86919046 87003927 = true := by
  have ha : logLo 86919046 1024 = (93595663755909/5120000000000 : Rat) := lo_bits CapPoints.e86919046 (by decide +kernel)
  have hb : logHi 87003927 1024 = (22852196117/1250000000 : Rat) := hi_bits CapPoints.e87003927 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b266 : blockOK 1024 87003927 87088891 = true := by
  have ha : logLo 87003927 1024 = (187198258983621/10240000000000 : Rat) := lo_bits CapPoints.e87003927 (by decide +kernel)
  have hb : logHi 87088891 1024 = (292529771147/16000000000 : Rat) := hi_bits CapPoints.e87088891 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b267 : blockOK 1024 87088891 87173938 = true := by
  have ha : logLo 87088891 1024 = (187212121927227/10240000000000 : Rat) := lo_bits CapPoints.e87088891 (by decide +kernel)
  have hb : logHi 87173938 1024 = (2925406015717/160000000000 : Rat) := hi_bits CapPoints.e87173938 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b268 : blockOK 1024 87173938 87259068 = true := by
  have ha : logLo 87173938 1024 = (18721905339903/1024000000000 : Rat) := lo_bits CapPoints.e87173938 (by decide +kernel)
  have hb : logHi 87259068 1024 = (731378579991/40000000000 : Rat) := hi_bits CapPoints.e87259068 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b269 : blockOK 1024 87259068 87344281 = true := by
  have ha : logLo 87259068 1024 = (187225984870833/10240000000000 : Rat) := lo_bits CapPoints.e87259068 (by decide +kernel)
  have hb : logHi 87344281 1024 = (1462865464229/80000000000 : Rat) := hi_bits CapPoints.e87344281 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b270 : blockOK 1024 87344281 87429578 = true := by
  have ha : logLo 87344281 1024 = (187239847814439/10240000000000 : Rat) := lo_bits CapPoints.e87344281 (by decide +kernel)
  have hb : logHi 87429578 1024 = (585167846541/32000000000 : Rat) := hi_bits CapPoints.e87429578 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b271 : blockOK 1024 87429578 87514958 = true := by
  have ha : logLo 87429578 1024 = (93623389643121/5120000000000 : Rat) := lo_bits CapPoints.e87429578 (by decide +kernel)
  have hb : logHi 87514958 1024 = (2926055841199/160000000000 : Rat) := hi_bits CapPoints.e87514958 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b272 : blockOK 1024 87514958 87600421 = true := by
  have ha : logLo 87514958 1024 = (23407580278731/1280000000000 : Rat) := lo_bits CapPoints.e87514958 (by decide +kernel)
  have hb : logHi 87600421 1024 = (1463082072723/80000000000 : Rat) := hi_bits CapPoints.e87600421 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b273 : blockOK 1024 87600421 87685968 = true := by
  have ha : logLo 87600421 1024 = (187267573701651/10240000000000 : Rat) := lo_bits CapPoints.e87600421 (by decide +kernel)
  have hb : logHi 87685968 1024 = (146319037697/8000000000 : Rat) := hi_bits CapPoints.e87685968 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b274 : blockOK 1024 87685968 87771598 = true := by
  have ha : logLo 87685968 1024 = (187281436645257/10240000000000 : Rat) := lo_bits CapPoints.e87685968 (by decide +kernel)
  have hb : logHi 87771598 1024 = (2926489058187/160000000000 : Rat) := hi_bits CapPoints.e87771598 (by decide +kernel)
  have hd := mkBD_endpoints (x := 668) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100151560074) (cap := 1525660528386) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N668
namespace N669
def base : BD := ⟨669, (13560727/524288 : Rat), (27121455/1048576 : Rat), (66618375498633/10240000000000 : Rat), (260255105541/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (266849324231052822415594339929879136230053697793076760736715506580516992409574888341704988174150128680866449993620885496438194008308091049522544081578349665220048039782534995210818900049418060077506565825374813324115398245947790341657405263423776930837147470700321148923659995992318295149405838889/54119540338309595294723088168417689014002885588117142829607170133006725155296745371425460125358865924495061608486643988289917883690740879134135578681802564905863732416395520317646029573740894274201695492094465360639937056246111908837132349623135585475165311516174663865838304014013600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2928655143127/160000000000 : Rat)
theorem core_eq : coreData 669 = base := by
  unfold coreData
  simp only [show 669 < NP by decide, ite_true, C669.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100223654211 + excess anchor 100223654211 ≤ 1526678176463 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1526678176463+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b275 : blockOK 1024 87771598 87857312 = true := by
  have ha : logLo 87771598 1024 = (9364418405853/512000000000 : Rat) := lo_bits CapPoints.e87771598 (by decide +kernel)
  have hb : logHi 87857312 1024 = (1463298681217/80000000000 : Rat) := hi_bits CapPoints.e87857312 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b276 : blockOK 1024 87857312 87943110 = true := by
  have ha : logLo 87857312 1024 = (187295299588863/10240000000000 : Rat) := lo_bits CapPoints.e87857312 (by decide +kernel)
  have hb : logHi 87943110 1024 = (182925873183/10000000000 : Rat) := hi_bits CapPoints.e87943110 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b277 : blockOK 1024 87943110 88028991 = true := by
  have ha : logLo 87943110 1024 = (187309162532469/10240000000000 : Rat) := lo_bits CapPoints.e87943110 (by decide +kernel)
  have hb : logHi 88028991 1024 = (117076891007/6400000000 : Rat) := hi_bits CapPoints.e88028991 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b278 : blockOK 1024 88028991 88114956 = true := by
  have ha : logLo 88028991 1024 = (11707255875267/640000000000 : Rat) := lo_bits CapPoints.e88028991 (by decide +kernel)
  have hb : logHi 88114956 1024 = (2927138883669/160000000000 : Rat) := hi_bits CapPoints.e88114956 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b279 : blockOK 1024 88114956 88201005 = true := by
  have ha : logLo 88114956 1024 = (93664978473939/5120000000000 : Rat) := lo_bits CapPoints.e88114956 (by decide +kernel)
  have hb : logHi 88201005 1024 = (731811796979/40000000000 : Rat) := hi_bits CapPoints.e88201005 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b280 : blockOK 1024 88201005 88287138 = true := by
  have ha : logLo 88201005 1024 = (187336888419681/10240000000000 : Rat) := lo_bits CapPoints.e88201005 (by decide +kernel)
  have hb : logHi 88287138 1024 = (292746379641/16000000000 : Rat) := hi_bits CapPoints.e88287138 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b281 : blockOK 1024 88287138 88373355 = true := by
  have ha : logLo 88287138 1024 = (187350751363287/10240000000000 : Rat) := lo_bits CapPoints.e88287138 (by decide +kernel)
  have hb : logHi 88373355 1024 = (2927572100657/160000000000 : Rat) := hi_bits CapPoints.e88373355 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b282 : blockOK 1024 88373355 88459657 = true := by
  have ha : logLo 88373355 1024 = (18735768283509/1024000000000 : Rat) := lo_bits CapPoints.e88373355 (by decide +kernel)
  have hb : logHi 88459657 1024 = (2927788709151/160000000000 : Rat) := hi_bits CapPoints.e88459657 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b283 : blockOK 1024 88459657 88546043 = true := by
  have ha : logLo 88459657 1024 = (23421443222337/1280000000000 : Rat) := lo_bits CapPoints.e88459657 (by decide +kernel)
  have hb : logHi 88546043 1024 = (1463948506699/80000000000 : Rat) := hi_bits CapPoints.e88546043 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b284 : blockOK 1024 88546043 88632513 = true := by
  have ha : logLo 88546043 1024 = (187378477250499/10240000000000 : Rat) := lo_bits CapPoints.e88546043 (by decide +kernel)
  have hb : logHi 88632513 1024 = (585601063529/32000000000 : Rat) := hi_bits CapPoints.e88632513 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b285 : blockOK 1024 88632513 88719068 = true := by
  have ha : logLo 88632513 1024 = (93692704361151/5120000000000 : Rat) := lo_bits CapPoints.e88632513 (by decide +kernel)
  have hb : logHi 88719068 1024 = (2928221926139/160000000000 : Rat) := hi_bits CapPoints.e88719068 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b286 : blockOK 1024 88719068 88805707 = true := by
  have ha : logLo 88719068 1024 = (46849817916477/2560000000000 : Rat) := lo_bits CapPoints.e88719068 (by decide +kernel)
  have hb : logHi 88805707 1024 = (1464165115193/80000000000 : Rat) := hi_bits CapPoints.e88805707 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b287 : blockOK 1024 88805707 88892431 = true := by
  have ha : logLo 88805707 1024 = (187406203137711/10240000000000 : Rat) := lo_bits CapPoints.e88805707 (by decide +kernel)
  have hb : logHi 88892431 1024 = (18303417743/1000000000 : Rat) := hi_bits CapPoints.e88892431 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b288 : blockOK 1024 88892431 88979240 = true := by
  have ha : logLo 88892431 1024 = (187420066081317/10240000000000 : Rat) := lo_bits CapPoints.e88892431 (by decide +kernel)
  have hb : logHi 88979240 1024 = (2928655143127/160000000000 : Rat) := hi_bits CapPoints.e88979240 (by decide +kernel)
  have hd := mkBD_endpoints (x := 669) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100223654211) (cap := 1526678176463) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N669
end W03Uniform.Budgets
