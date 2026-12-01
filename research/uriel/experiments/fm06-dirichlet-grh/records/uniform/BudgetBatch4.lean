import BudgetBridge
import WeightData
import RemainderBits
import Ces677
import Ces678
import Ces679
import Ces680
import Ces681
import Ces682
import Ces683
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N677
def base : BD := ⟨677, (27283133/1048576 : Rat), (13641567/524288 : Rat), (16684052629821/2560000000000 : Rat), (1042861594363/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (243753258248506534640217718629734527808829261089879470158929838874694162772951114902964595134005507090093465955694201465660714214332026449407409162254240806505060925194754425676067265042795247240822868645836121359573096897000712012282874600747569625310877732919727588339417068759353621161369060428574513/49315998176961912235554056308765271772498017469087041466336896926341314243962916845748479135552263702768728930240586441177281352170118100183947972989163132849949079254581086725292403280834799980212101403607144804160257523007819508032566156535285317179560588796622033050434227826337780891200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2946200431141/160000000000 : Rat)
theorem core_eq : coreData 677 = base := by
  unfold coreData
  simp only [show 677 < NP by decide, ite_true, C677.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100694013013 + excess anchor 100694013013 ≤ 1533617257226 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1533617257226+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b387 : blockOK 1024 97911003 98006619 = true := by
  have ha : logLo 97911003 1024 = (94205633274573/5120000000000 : Rat) := lo_bits CapPoints.e97911003 (by decide +kernel)
  have hb : logHi 98006619 1024 = (184008915653/10000000000 : Rat) := hi_bits CapPoints.e98006619 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b388 : blockOK 1024 98006619 98102328 = true := by
  have ha : logLo 98006619 1024 = (188418198020949/10240000000000 : Rat) := lo_bits CapPoints.e98006619 (by decide +kernel)
  have hb : logHi 98102328 1024 = (588850190939/32000000000 : Rat) := hi_bits CapPoints.e98102328 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b389 : blockOK 1024 98102328 98198131 = true := by
  have ha : logLo 98102328 1024 = (11776570593297/640000000000 : Rat) := lo_bits CapPoints.e98102328 (by decide +kernel)
  have hb : logHi 98198131 1024 = (2944467563189/160000000000 : Rat) := hi_bits CapPoints.e98198131 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b390 : blockOK 1024 98198131 98294027 = true := by
  have ha : logLo 98198131 1024 = (94219496218179/5120000000000 : Rat) := lo_bits CapPoints.e98198131 (by decide +kernel)
  have hb : logHi 98294027 1024 = (736143966859/40000000000 : Rat) := hi_bits CapPoints.e98294027 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b391 : blockOK 1024 98294027 98390017 = true := by
  have ha : logLo 98294027 1024 = (188445923908161/10240000000000 : Rat) := lo_bits CapPoints.e98294027 (by decide +kernel)
  have hb : logHi 98390017 1024 = (294479247593/16000000000 : Rat) := hi_bits CapPoints.e98390017 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b392 : blockOK 1024 98390017 98486101 = true := by
  have ha : logLo 98390017 1024 = (188459786851767/10240000000000 : Rat) := lo_bits CapPoints.e98390017 (by decide +kernel)
  have hb : logHi 98486101 1024 = (2944900780177/160000000000 : Rat) := hi_bits CapPoints.e98486101 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b393 : blockOK 1024 98486101 98582278 = true := by
  have ha : logLo 98486101 1024 = (18846671832357/1024000000000 : Rat) := lo_bits CapPoints.e98486101 (by decide +kernel)
  have hb : logHi 98582278 1024 = (2945117388671/160000000000 : Rat) := hi_bits CapPoints.e98582278 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b394 : blockOK 1024 98582278 98678549 = true := by
  have ha : logLo 98582278 1024 = (23560072658397/1280000000000 : Rat) := lo_bits CapPoints.e98582278 (by decide +kernel)
  have hb : logHi 98678549 1024 = (1472612846459/80000000000 : Rat) := hi_bits CapPoints.e98678549 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b395 : blockOK 1024 98678549 98774914 = true := by
  have ha : logLo 98678549 1024 = (188487512738979/10240000000000 : Rat) := lo_bits CapPoints.e98678549 (by decide +kernel)
  have hb : logHi 98774914 1024 = (736360575353/40000000000 : Rat) := hi_bits CapPoints.e98774914 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b396 : blockOK 1024 98774914 98871373 = true := by
  have ha : logLo 98774914 1024 = (37700275136517/2048000000000 : Rat) := lo_bits CapPoints.e98774914 (by decide +kernel)
  have hb : logHi 98871373 1024 = (2945550605659/160000000000 : Rat) := hi_bits CapPoints.e98871373 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b397 : blockOK 1024 98871373 98967927 = true := by
  have ha : logLo 98871373 1024 = (47127076788597/2560000000000 : Rat) := lo_bits CapPoints.e98871373 (by decide +kernel)
  have hb : logHi 98967927 1024 = (1472829454953/80000000000 : Rat) := hi_bits CapPoints.e98967927 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b398 : blockOK 1024 98967927 99064575 = true := by
  have ha : logLo 98967927 1024 = (188515238626191/10240000000000 : Rat) := lo_bits CapPoints.e98967927 (by decide +kernel)
  have hb : logHi 99064575 1024 = (1841172199/100000000 : Rat) := hi_bits CapPoints.e99064575 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b399 : blockOK 1024 99064575 99161317 = true := by
  have ha : logLo 99064575 1024 = (188529101569797/10240000000000 : Rat) := lo_bits CapPoints.e99064575 (by decide +kernel)
  have hb : logHi 99161317 1024 = (2945983822647/160000000000 : Rat) := hi_bits CapPoints.e99161317 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b400 : blockOK 1024 99161317 99258154 = true := by
  have ha : logLo 99161317 1024 = (117835020651/6400000000 : Rat) := lo_bits CapPoints.e99161317 (by decide +kernel)
  have hb : logHi 99258154 1024 = (2946200431141/160000000000 : Rat) := hi_bits CapPoints.e99258154 (by decide +kernel)
  have hd := mkBD_endpoints (x := 677) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100694013013) (cap := 1533617257226) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N677
namespace N678
def base : BD := ⟨678, (6825819/262144 : Rat), (27303277/1048576 : Rat), (6675007346289/1024000000000 : Rat), (1043078202857/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (975307805520098225205425249705045279433918927644057602949341835176435322163609045057481464507895122719337589625379741046872115756293780423165793023850384580787614947488957121415701297674508674236879892617872737526164590201051745786872115127891059940231757387508536922842749213634341169723338727756017427/197263992707847648942216225235061087089992069876348165865347587705365256975851667382993916542209054811074915720962345764709125408680472400735791891956652531399796317018324346901169613123339199920848405614428579216641030092031278032130264626141141268718242355186488132201736911305351123564800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2948366516081/160000000000 : Rat)
theorem core_eq : coreData 678 = base := by
  unfold coreData
  simp only [show 678 < NP by decide, ite_true, C678.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100750864471 + excess anchor 100750864471 ≤ 1534462090585 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1534462090585+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b401 : blockOK 1024 99258154 99355085 = true := by
  have ha : logLo 99258154 1024 = (94274947992603/5120000000000 : Rat) := lo_bits CapPoints.e99258154 (by decide +kernel)
  have hb : logHi 99355085 1024 = (736577183847/40000000000 : Rat) := hi_bits CapPoints.e99355085 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b402 : blockOK 1024 99355085 99452111 = true := by
  have ha : logLo 99355085 1024 = (188556827457009/10240000000000 : Rat) := lo_bits CapPoints.e99355085 (by decide +kernel)
  have hb : logHi 99452111 1024 = (1473262671941/80000000000 : Rat) := hi_bits CapPoints.e99452111 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b403 : blockOK 1024 99452111 99549232 = true := by
  have ha : logLo 99452111 1024 = (37714138080123/2048000000000 : Rat) := lo_bits CapPoints.e99452111 (by decide +kernel)
  have hb : logHi 99549232 1024 = (2946633648129/160000000000 : Rat) := hi_bits CapPoints.e99549232 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b404 : blockOK 1024 99549232 99646448 = true := by
  have ha : logLo 99549232 1024 = (94288810936209/5120000000000 : Rat) := lo_bits CapPoints.e99549232 (by decide +kernel)
  have hb : logHi 99646448 1024 = (2946850256623/160000000000 : Rat) := hi_bits CapPoints.e99646448 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b405 : blockOK 1024 99646448 99743758 = true := by
  have ha : logLo 99646448 1024 = (23573935602003/1280000000000 : Rat) := lo_bits CapPoints.e99646448 (by decide +kernel)
  have hb : logHi 99743758 1024 = (294695856087/16000000000 : Rat) := hi_bits CapPoints.e99743758 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b406 : blockOK 1024 99743758 99841164 = true := by
  have ha : logLo 99743758 1024 = (188598416287827/10240000000000 : Rat) := lo_bits CapPoints.e99743758 (by decide +kernel)
  have hb : logHi 99841164 1024 = (2947066865117/160000000000 : Rat) := hi_bits CapPoints.e99841164 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b407 : blockOK 1024 99841164 99938665 = true := by
  have ha : logLo 99841164 1024 = (18860534775963/1024000000000 : Rat) := lo_bits CapPoints.e99841164 (by decide +kernel)
  have hb : logHi 99938665 1024 = (2947283473611/160000000000 : Rat) := hi_bits CapPoints.e99938665 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b408 : blockOK 1024 99938665 100036261 = true := by
  have ha : logLo 99938665 1024 = (47154802675809/2560000000000 : Rat) := lo_bits CapPoints.e99938665 (by decide +kernel)
  have hb : logHi 100036261 1024 = (1473695888929/80000000000 : Rat) := hi_bits CapPoints.e100036261 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b409 : blockOK 1024 100036261 100133952 = true := by
  have ha : logLo 100036261 1024 = (188626142175039/10240000000000 : Rat) := lo_bits CapPoints.e100036261 (by decide +kernel)
  have hb : logHi 100133952 1024 = (184225524147/10000000000 : Rat) := hi_bits CapPoints.e100133952 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b410 : blockOK 1024 100133952 100231739 = true := by
  have ha : logLo 100133952 1024 = (37728001023729/2048000000000 : Rat) := lo_bits CapPoints.e100133952 (by decide +kernel)
  have hb : logHi 100231739 1024 = (2947716690599/160000000000 : Rat) := hi_bits CapPoints.e100231739 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b411 : blockOK 1024 100231739 100329621 = true := by
  have ha : logLo 100231739 1024 = (11790433536903/640000000000 : Rat) := lo_bits CapPoints.e100231739 (by decide +kernel)
  have hb : logHi 100329621 1024 = (2947933299093/160000000000 : Rat) := hi_bits CapPoints.e100329621 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b412 : blockOK 1024 100329621 100427599 = true := by
  have ha : logLo 100329621 1024 = (94330399767027/5120000000000 : Rat) := lo_bits CapPoints.e100329621 (by decide +kernel)
  have hb : logHi 100427599 1024 = (147402080167/8000000000 : Rat) := hi_bits CapPoints.e100427599 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b413 : blockOK 1024 100427599 100525672 = true := by
  have ha : logLo 100427599 1024 = (188667731005857/10240000000000 : Rat) := lo_bits CapPoints.e100427599 (by decide +kernel)
  have hb : logHi 100525672 1024 = (2948149907587/160000000000 : Rat) := hi_bits CapPoints.e100525672 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b414 : blockOK 1024 100525672 100623841 = true := by
  have ha : logLo 100525672 1024 = (9433733123883/512000000000 : Rat) := lo_bits CapPoints.e100525672 (by decide +kernel)
  have hb : logHi 100623841 1024 = (2948366516081/160000000000 : Rat) := hi_bits CapPoints.e100623841 (by decide +kernel)
  have hd := mkBD_endpoints (x := 678) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100750864471) (cap := 1534462090585) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N678
namespace N679
def base : BD := ⟨679, (27323403/1048576 : Rat), (6830851/262144 : Rat), (66770867878299/10240000000000 : Rat), (521701557799/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (60975106861956691602802564115493400000560054018220591348391524744714148017737688322967299544350043557386659216126199492870892385228574984243147213637392984861220626230452031655826657392373364574471723683441753998872904815495971940145118160400944286967268604263158482893190952824727266203963540058595347/12328999544240478058888514077191317943124504367271760366584224231585328560990729211437119783888065925692182232560146610294320338042529525045986993247290783212487269813645271681323100820208699995053025350901786201040064380751954877008141539133821329294890147199155508262608556956584445222800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1475212148387/80000000000 : Rat)
theorem core_eq : coreData 679 = base := by
  unfold coreData
  simp only [show 679 < NP by decide, ite_true, C679.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100822896587 + excess anchor 100822896587 ≤ 1535477394783 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1535477394783+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b415 : blockOK 1024 100623841 100722106 = true := by
  have ha : logLo 100623841 1024 = (94344262710633/5120000000000 : Rat) := lo_bits CapPoints.e100623841 (by decide +kernel)
  have hb : logHi 100722106 1024 = (368559352541/20000000000 : Rat) := hi_bits CapPoints.e100722106 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b416 : blockOK 1024 100722106 100820467 = true := by
  have ha : logLo 100722106 1024 = (188695456893069/10240000000000 : Rat) := lo_bits CapPoints.e100722106 (by decide +kernel)
  have hb : logHi 100820467 1024 = (1474345714411/80000000000 : Rat) := hi_bits CapPoints.e100820467 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b417 : blockOK 1024 100820467 100918924 = true := by
  have ha : logLo 100820467 1024 = (7548372793467/409600000000 : Rat) := lo_bits CapPoints.e100820467 (by decide +kernel)
  have hb : logHi 100918924 1024 = (2948799733069/160000000000 : Rat) := hi_bits CapPoints.e100918924 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b418 : blockOK 1024 100918924 101017477 = true := by
  have ha : logLo 100918924 1024 = (94358125654239/5120000000000 : Rat) := lo_bits CapPoints.e100918924 (by decide +kernel)
  have hb : logHi 101017477 1024 = (2949016341563/160000000000 : Rat) := hi_bits CapPoints.e101017477 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b419 : blockOK 1024 101017477 101116126 = true := by
  have ha : logLo 101017477 1024 = (47182528563021/2560000000000 : Rat) := lo_bits CapPoints.e101017477 (by decide +kernel)
  have hb : logHi 101116126 1024 = (294912464581/16000000000 : Rat) := hi_bits CapPoints.e101116126 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b420 : blockOK 1024 101116126 101214872 = true := by
  have ha : logLo 101116126 1024 = (188737045723887/10240000000000 : Rat) := lo_bits CapPoints.e101116126 (by decide +kernel)
  have hb : logHi 101214872 1024 = (92166914197/5000000000 : Rat) := hi_bits CapPoints.e101214872 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b421 : blockOK 1024 101214872 101313714 = true := by
  have ha : logLo 101214872 1024 = (188750908667493/10240000000000 : Rat) := lo_bits CapPoints.e101214872 (by decide +kernel)
  have hb : logHi 101313714 1024 = (2949449558551/160000000000 : Rat) := hi_bits CapPoints.e101313714 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b422 : blockOK 1024 101313714 101412653 = true := by
  have ha : logLo 101313714 1024 = (5898682504353/320000000000 : Rat) := lo_bits CapPoints.e101313714 (by decide +kernel)
  have hb : logHi 101412653 1024 = (1474778931399/80000000000 : Rat) := hi_bits CapPoints.e101412653 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b423 : blockOK 1024 101412653 101511688 = true := by
  have ha : logLo 101412653 1024 = (188764771611099/10240000000000 : Rat) := lo_bits CapPoints.e101412653 (by decide +kernel)
  have hb : logHi 101511688 1024 = (737443617823/40000000000 : Rat) := hi_bits CapPoints.e101511688 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b424 : blockOK 1024 101511688 101610820 = true := by
  have ha : logLo 101511688 1024 = (37755726910941/2048000000000 : Rat) := lo_bits CapPoints.e101511688 (by decide +kernel)
  have hb : logHi 101610820 1024 = (2949882775539/160000000000 : Rat) := hi_bits CapPoints.e101610820 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b425 : blockOK 1024 101610820 101710049 = true := by
  have ha : logLo 101610820 1024 = (47196391506627/2560000000000 : Rat) := lo_bits CapPoints.e101610820 (by decide +kernel)
  have hb : logHi 101710049 1024 = (2950099384033/160000000000 : Rat) := hi_bits CapPoints.e101710049 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b426 : blockOK 1024 101710049 101809375 = true := by
  have ha : logLo 101710049 1024 = (94399714485057/5120000000000 : Rat) := lo_bits CapPoints.e101710049 (by decide +kernel)
  have hb : logHi 101809375 1024 = (73755192207/4000000000 : Rat) := hi_bits CapPoints.e101809375 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b427 : blockOK 1024 101809375 101908798 = true := by
  have ha : logLo 101809375 1024 = (188806360441917/10240000000000 : Rat) := lo_bits CapPoints.e101809375 (by decide +kernel)
  have hb : logHi 101908798 1024 = (1475212148387/80000000000 : Rat) := hi_bits CapPoints.e101908798 (by decide +kernel)
  have hd := mkBD_endpoints (x := 679) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100822896587) (cap := 1535477394783) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N679
namespace N680
def base : BD := ⟨680, (6835879/262144 : Rat), (27343517/1048576 : Rat), (13356946164381/2048000000000 : Rat), (260904931023/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3903578998552755285037739963537764092682187180971917376577631090608975645308691525485065009195793254183449680482250577360702678020466436063109970516133611937003522543163228326458565482342185790244217911758263028498652256910490556893963725485185757810280474851171291074210994447832886629454683182203411083/789055970831390595768864900940244348359968279505392663461390350821461027903406669531975666168836219244299662883849383058836501634721889602943167567826610125599185268073297387604678452493356799683393622457714316866564120368125112128521058504564565074872969420745952528806947645221404494259200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1476295190857/80000000000 : Rat)
theorem core_eq : coreData 680 = base := by
  unfold coreData
  simp only [show 680 < NP by decide, ite_true, C680.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100879729618 + excess anchor 100879729618 ≤ 1536321701582 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1536321701582+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b428 : blockOK 1024 101908798 102008318 = true := by
  have ha : logLo 101908798 1024 = (188820223385523/10240000000000 : Rat) := lo_bits CapPoints.e101908798 (by decide +kernel)
  have hb : logHi 102008318 1024 = (2950532601021/160000000000 : Rat) := hi_bits CapPoints.e102008318 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b429 : blockOK 1024 102008318 102107935 = true := by
  have ha : logLo 102008318 1024 = (94413577428663/5120000000000 : Rat) := lo_bits CapPoints.e102008318 (by decide +kernel)
  have hb : logHi 102107935 1024 = (590149841903/32000000000 : Rat) := hi_bits CapPoints.e102107935 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b430 : blockOK 1024 102107935 102207649 = true := by
  have ha : logLo 102107935 1024 = (47210254450233/2560000000000 : Rat) := lo_bits CapPoints.e102107935 (by decide +kernel)
  have hb : logHi 102207649 1024 = (1475428756881/80000000000 : Rat) := hi_bits CapPoints.e102207649 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b431 : blockOK 1024 102207649 102307461 = true := by
  have ha : logLo 102207649 1024 = (37769589854547/2048000000000 : Rat) := lo_bits CapPoints.e102207649 (by decide +kernel)
  have hb : logHi 102307461 1024 = (2950965818009/160000000000 : Rat) := hi_bits CapPoints.e102307461 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b432 : blockOK 1024 102307461 102407370 = true := by
  have ha : logLo 102307461 1024 = (94427440372269/5120000000000 : Rat) := lo_bits CapPoints.e102307461 (by decide +kernel)
  have hb : logHi 102407370 1024 = (2951182426503/160000000000 : Rat) := hi_bits CapPoints.e102407370 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b433 : blockOK 1024 102407370 102507377 = true := by
  have ha : logLo 102407370 1024 = (11804296480509/640000000000 : Rat) := lo_bits CapPoints.e102407370 (by decide +kernel)
  have hb : logHi 102507377 1024 = (11805162923/640000000 : Rat) := hi_bits CapPoints.e102507377 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b434 : blockOK 1024 102507377 102607481 = true := by
  have ha : logLo 102507377 1024 = (188875675159947/10240000000000 : Rat) := lo_bits CapPoints.e102507377 (by decide +kernel)
  have hb : logHi 102607481 1024 = (737876834811/40000000000 : Rat) := hi_bits CapPoints.e102607481 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b435 : blockOK 1024 102607481 102707683 = true := by
  have ha : logLo 102607481 1024 = (188889538103553/10240000000000 : Rat) := lo_bits CapPoints.e102607481 (by decide +kernel)
  have hb : logHi 102707683 1024 = (2951615643491/160000000000 : Rat) := hi_bits CapPoints.e102707683 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b436 : blockOK 1024 102707683 102807983 = true := by
  have ha : logLo 102707683 1024 = (47224117393839/2560000000000 : Rat) := lo_bits CapPoints.e102707683 (by decide +kernel)
  have hb : logHi 102807983 1024 = (590366450397/32000000000 : Rat) := hi_bits CapPoints.e102807983 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b437 : blockOK 1024 102807983 102908381 = true := by
  have ha : logLo 102807983 1024 = (94455166259481/5120000000000 : Rat) := lo_bits CapPoints.e102807983 (by decide +kernel)
  have hb : logHi 102908381 1024 = (368992569529/20000000000 : Rat) := hi_bits CapPoints.e102908381 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b438 : blockOK 1024 102908381 103008877 = true := by
  have ha : logLo 102908381 1024 = (37783452798153/2048000000000 : Rat) := lo_bits CapPoints.e102908381 (by decide +kernel)
  have hb : logHi 103008877 1024 = (1476078582363/80000000000 : Rat) := hi_bits CapPoints.e103008877 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b439 : blockOK 1024 103008877 103109471 = true := by
  have ha : logLo 103008877 1024 = (188931126934371/10240000000000 : Rat) := lo_bits CapPoints.e103008877 (by decide +kernel)
  have hb : logHi 103109471 1024 = (2952265468973/160000000000 : Rat) := hi_bits CapPoints.e103109471 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b440 : blockOK 1024 103109471 103210163 = true := by
  have ha : logLo 103109471 1024 = (94469029203087/5120000000000 : Rat) := lo_bits CapPoints.e103109471 (by decide +kernel)
  have hb : logHi 103210163 1024 = (147618688661/8000000000 : Rat) := hi_bits CapPoints.e103210163 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b441 : blockOK 1024 103210163 103310954 = true := by
  have ha : logLo 103210163 1024 = (188944989877977/10240000000000 : Rat) := lo_bits CapPoints.e103210163 (by decide +kernel)
  have hb : logHi 103310954 1024 = (1476295190857/80000000000 : Rat) := hi_bits CapPoints.e103310954 (by decide +kernel)
  have hd := mkBD_endpoints (x := 680) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100879729618) (cap := 1536321701582) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N680
namespace N681
def base : BD := ⟨681, (13681807/524288 : Rat), (27363615/1048576 : Rat), (66798593765511/10240000000000 : Rat), (521918166293/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (244046732217195043810567008462598933151930695549377167264122263575799271417126605258518854947412200152321668737140295525730372853830891935624022997991479688343941549672491468093616541147429859011003408186820196125472294212194768790826396097785352027122964512732483556196810426128981069741091183095660763/49315998176961912235554056308765271772498017469087041466336896926341314243962916845748479135552263702768728930240586441177281352170118100183947972989163132849949079254581086725292403280834799980212101403607144804160257523007819508032566156535285317179560588796622033050434227826337780891200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1477378233327/80000000000 : Rat)
theorem core_eq : coreData 681 = base := by
  unfold coreData
  simp only [show 681 < NP by decide, ite_true, C681.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100936551478 + excess anchor 100936551478 ≤ 1537165725618 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1537165725618+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b442 : blockOK 1024 103310954 103411843 = true := by
  have ha : logLo 103310954 1024 = (188958852821583/10240000000000 : Rat) := lo_bits CapPoints.e103310954 (by decide +kernel)
  have hb : logHi 103411843 1024 = (2952698685961/160000000000 : Rat) := hi_bits CapPoints.e103411843 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b443 : blockOK 1024 103411843 103512831 = true := by
  have ha : logLo 103411843 1024 = (94482892146693/5120000000000 : Rat) := lo_bits CapPoints.e103411843 (by decide +kernel)
  have hb : logHi 103512831 1024 = (590583058891/32000000000 : Rat) := hi_bits CapPoints.e103512831 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b444 : blockOK 1024 103512831 103613917 = true := by
  have ha : logLo 103512831 1024 = (1476403494039/80000000000 : Rat) := lo_bits CapPoints.e103512831 (by decide +kernel)
  have hb : logHi 103613917 1024 = (1476511799351/80000000000 : Rat) := hi_bits CapPoints.e103613917 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b445 : blockOK 1024 103613917 103715102 = true := by
  have ha : logLo 103613917 1024 = (37797315741759/2048000000000 : Rat) := lo_bits CapPoints.e103613917 (by decide +kernel)
  have hb : logHi 103715102 1024 = (738310051799/40000000000 : Rat) := hi_bits CapPoints.e103715102 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b446 : blockOK 1024 103715102 103816386 = true := by
  have ha : logLo 103715102 1024 = (189000441652401/10240000000000 : Rat) := lo_bits CapPoints.e103715102 (by decide +kernel)
  have hb : logHi 103816386 1024 = (2953348511443/160000000000 : Rat) := hi_bits CapPoints.e103816386 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b447 : blockOK 1024 103816386 103917769 = true := by
  have ha : logLo 103816386 1024 = (47251843281051/2560000000000 : Rat) := lo_bits CapPoints.e103816386 (by decide +kernel)
  have hb : logHi 103917769 1024 = (2953565119937/160000000000 : Rat) := hi_bits CapPoints.e103917769 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b448 : blockOK 1024 103917769 104019251 = true := by
  have ha : logLo 103917769 1024 = (18902123606781/1024000000000 : Rat) := lo_bits CapPoints.e103917769 (by decide +kernel)
  have hb : logHi 104019251 1024 = (369209178023/20000000000 : Rat) := hi_bits CapPoints.e104019251 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b449 : blockOK 1024 104019251 104120832 = true := by
  have ha : logLo 104019251 1024 = (189028167539613/10240000000000 : Rat) := lo_bits CapPoints.e104019251 (by decide +kernel)
  have hb : logHi 104120832 1024 = (2953781728431/160000000000 : Rat) := hi_bits CapPoints.e104120832 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b450 : blockOK 1024 104120832 104222512 = true := by
  have ha : logLo 104120832 1024 = (23629387376427/1280000000000 : Rat) := lo_bits CapPoints.e104120832 (by decide +kernel)
  have hb : logHi 104222512 1024 = (118159933477/6400000000 : Rat) := hi_bits CapPoints.e104222512 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b451 : blockOK 1024 104222512 104324291 = true := by
  have ha : logLo 104222512 1024 = (94524480977511/5120000000000 : Rat) := lo_bits CapPoints.e104222512 (by decide +kernel)
  have hb : logHi 104324291 1024 = (738526660293/40000000000 : Rat) := hi_bits CapPoints.e104324291 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b452 : blockOK 1024 104324291 104426170 = true := by
  have ha : logLo 104324291 1024 = (7562235737073/409600000000 : Rat) := lo_bits CapPoints.e104324291 (by decide +kernel)
  have hb : logHi 104426170 1024 = (1477161624833/80000000000 : Rat) := hi_bits CapPoints.e104426170 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b453 : blockOK 1024 104426170 104528148 = true := by
  have ha : logLo 104426170 1024 = (189069756370431/10240000000000 : Rat) := lo_bits CapPoints.e104426170 (by decide +kernel)
  have hb : logHi 104528148 1024 = (2954431553913/160000000000 : Rat) := hi_bits CapPoints.e104528148 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b454 : blockOK 1024 104528148 104630226 = true := by
  have ha : logLo 104528148 1024 = (94538343921117/5120000000000 : Rat) := lo_bits CapPoints.e104528148 (by decide +kernel)
  have hb : logHi 104630226 1024 = (2954648162407/160000000000 : Rat) := hi_bits CapPoints.e104630226 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b455 : blockOK 1024 104630226 104732403 = true := by
  have ha : logLo 104630226 1024 = (2363631884823/128000000000 : Rat) := lo_bits CapPoints.e104630226 (by decide +kernel)
  have hb : logHi 104732403 1024 = (1477378233327/80000000000 : Rat) := hi_bits CapPoints.e104732403 (by decide +kernel)
  have hd := mkBD_endpoints (x := 681) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100936551478) (cap := 1537165725618) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N681
namespace N682
def base : BD := ⟨682, (13691849/524288 : Rat), (27383699/1048576 : Rat), (66812456709117/10240000000000 : Rat), (26101323527/4000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (88770750115343934980478974713785536131131246146065163054750840650150436014133322596100995759826288085665423300180982654340124772619488820921218649068897269102531955515593802009606342864972845581235606878551281477846197706378793081904608452179821249802483329867695405431132250789002684743024343445825107/17933090246167968085656020475914644280908369988758924169577053427760477906895606125726719685655368619188628701905667796791738673516406581885071990177877502854526937910756758809197237556667199992804400510402598110603730008366479821102751329649194660792567486835135284745612446482304647596800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1478461275797/80000000000 : Rat)
theorem core_eq : coreData 682 = base := by
  unfold coreData
  simp only [show 682 < NP by decide, ite_true, C682.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*100993363473 + excess anchor 100993363473 ≤ 1538009491754 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1538009491754+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b456 : blockOK 1024 104732403 104834680 = true := by
  have ha : logLo 104732403 1024 = (189097482257643/10240000000000 : Rat) := lo_bits CapPoints.e104732403 (by decide +kernel)
  have hb : logHi 104834680 1024 = (2954864770901/160000000000 : Rat) := hi_bits CapPoints.e104834680 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b457 : blockOK 1024 104834680 104937057 = true := by
  have ha : logLo 104834680 1024 = (94552206864723/5120000000000 : Rat) := lo_bits CapPoints.e104834680 (by decide +kernel)
  have hb : logHi 104937057 1024 = (591016275879/32000000000 : Rat) := hi_bits CapPoints.e104937057 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b458 : blockOK 1024 104937057 105039534 = true := by
  have ha : logLo 104937057 1024 = (47279569168263/2560000000000 : Rat) := lo_bits CapPoints.e104937057 (by decide +kernel)
  have hb : logHi 105039534 1024 = (1477594841821/80000000000 : Rat) := hi_bits CapPoints.e105039534 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b459 : blockOK 1024 105039534 105142111 = true := by
  have ha : logLo 105039534 1024 = (37825041628971/2048000000000 : Rat) := lo_bits CapPoints.e105039534 (by decide +kernel)
  have hb : logHi 105142111 1024 = (369425786517/20000000000 : Rat) := hi_bits CapPoints.e105142111 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b460 : blockOK 1024 105142111 105244788 = true := by
  have ha : logLo 105142111 1024 = (189139071088461/10240000000000 : Rat) := lo_bits CapPoints.e105142111 (by decide +kernel)
  have hb : logHi 105244788 1024 = (2955514596383/160000000000 : Rat) := hi_bits CapPoints.e105244788 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b461 : blockOK 1024 105244788 105347566 = true := by
  have ha : logLo 105244788 1024 = (23643250320033/1280000000000 : Rat) := lo_bits CapPoints.e105244788 (by decide +kernel)
  have hb : logHi 105347566 1024 = (2955731204877/160000000000 : Rat) := hi_bits CapPoints.e105347566 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b462 : blockOK 1024 105347566 105450444 = true := by
  have ha : logLo 105347566 1024 = (18915986550387/1024000000000 : Rat) := lo_bits CapPoints.e105347566 (by decide +kernel)
  have hb : logHi 105450444 1024 = (738959877281/40000000000 : Rat) := hi_bits CapPoints.e105450444 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b463 : blockOK 1024 105450444 105553422 = true := by
  have ha : logLo 105450444 1024 = (189166796975673/10240000000000 : Rat) := lo_bits CapPoints.e105450444 (by decide +kernel)
  have hb : logHi 105553422 1024 = (1478028058809/80000000000 : Rat) := hi_bits CapPoints.e105553422 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b464 : blockOK 1024 105553422 105656501 = true := by
  have ha : logLo 105553422 1024 = (189180659919279/10240000000000 : Rat) := lo_bits CapPoints.e105553422 (by decide +kernel)
  have hb : logHi 105656501 1024 = (591232884373/32000000000 : Rat) := hi_bits CapPoints.e105656501 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b465 : blockOK 1024 105656501 105759681 = true := by
  have ha : logLo 105656501 1024 = (94593795695541/5120000000000 : Rat) := lo_bits CapPoints.e105656501 (by decide +kernel)
  have hb : logHi 105759681 1024 = (92383522691/5000000000 : Rat) := hi_bits CapPoints.e105759681 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b466 : blockOK 1024 105759681 105862961 = true := by
  have ha : logLo 105759681 1024 = (37838904572577/2048000000000 : Rat) := lo_bits CapPoints.e105759681 (by decide +kernel)
  have hb : logHi 105862961 1024 = (1478244667303/80000000000 : Rat) := hi_bits CapPoints.e105862961 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b467 : blockOK 1024 105862961 105966342 = true := by
  have ha : logLo 105862961 1024 = (189208385806491/10240000000000 : Rat) := lo_bits CapPoints.e105862961 (by decide +kernel)
  have hb : logHi 105966342 1024 = (2956597638853/160000000000 : Rat) := hi_bits CapPoints.e105966342 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b468 : blockOK 1024 105966342 106069824 = true := by
  have ha : logLo 105966342 1024 = (94607658639147/5120000000000 : Rat) := lo_bits CapPoints.e105966342 (by decide +kernel)
  have hb : logHi 106069824 1024 = (2956814247347/160000000000 : Rat) := hi_bits CapPoints.e106069824 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b469 : blockOK 1024 106069824 106173407 = true := by
  have ha : logLo 106069824 1024 = (1892291802219/102400000000 : Rat) := lo_bits CapPoints.e106069824 (by decide +kernel)
  have hb : logHi 106173407 1024 = (1478461275797/80000000000 : Rat) := hi_bits CapPoints.e106173407 (by decide +kernel)
  have hd := mkBD_endpoints (x := 682) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 100993363473) (cap := 1538009491754) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N682
namespace N683
def base : BD := ⟨683, (13701883/524288 : Rat), (27403767/1048576 : Rat), (66826319652723/10240000000000 : Rat), (522134774787/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (83391629521372637638390250694189836275704250312382287855751570891797490826975437438461747437960349152799973194493162341703712054318432579557765745512617994320686584906012830783140263782556704894360720213110651630977227619061107651835705280767342388769188068581452082001074586257856480988700608288572498377/16841413377432493028441710229443340310308072965693224660754050300345558814313336102823105624791098054495520929677160269662041581766095331212818232775799209868257610565439441116687355720405084193242432629331839950620727944107170361993121342456799935816819941074046424286723288802694352174344800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1479544318267/80000000000 : Rat)
theorem core_eq : coreData 683 = base := by
  unfold coreData
  simp only [show 683 < NP by decide, ite_true, C683.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101050162982 + excess anchor 101050162982 ≤ 1538852950088 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1538852950088+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b470 : blockOK 1024 106173407 106277091 = true := by
  have ha : logLo 106173407 1024 = (189236111693703/10240000000000 : Rat) := lo_bits CapPoints.e106173407 (by decide +kernel)
  have hb : logHi 106277091 1024 = (369642395011/20000000000 : Rat) := hi_bits CapPoints.e106277091 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b471 : blockOK 1024 106277091 106380877 = true := by
  have ha : logLo 106277091 1024 = (189249974637309/10240000000000 : Rat) := lo_bits CapPoints.e106277091 (by decide +kernel)
  have hb : logHi 106380877 1024 = (591449492867/32000000000 : Rat) := hi_bits CapPoints.e106380877 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b472 : blockOK 1024 106380877 106484764 = true := by
  have ha : logLo 106380877 1024 = (23657113263639/1280000000000 : Rat) := lo_bits CapPoints.e106380877 (by decide +kernel)
  have hb : logHi 106484764 1024 = (2957464072829/160000000000 : Rat) := hi_bits CapPoints.e106484764 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b473 : blockOK 1024 106484764 106588753 = true := by
  have ha : logLo 106484764 1024 = (94635384526359/5120000000000 : Rat) := lo_bits CapPoints.e106484764 (by decide +kernel)
  have hb : logHi 106588753 1024 = (739393094269/40000000000 : Rat) := hi_bits CapPoints.e106588753 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b474 : blockOK 1024 106588753 106692843 = true := by
  have ha : logLo 106588753 1024 = (189277700524521/10240000000000 : Rat) := lo_bits CapPoints.e106588753 (by decide +kernel)
  have hb : logHi 106692843 1024 = (2957680681323/160000000000 : Rat) := hi_bits CapPoints.e106692843 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b475 : blockOK 1024 106692843 106797035 = true := by
  have ha : logLo 106692843 1024 = (47321157999081/2560000000000 : Rat) := lo_bits CapPoints.e106692843 (by decide +kernel)
  have hb : logHi 106797035 1024 = (2957897289817/160000000000 : Rat) := hi_bits CapPoints.e106797035 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b476 : blockOK 1024 106797035 106901328 = true := by
  have ha : logLo 106797035 1024 = (18929849493993/1024000000000 : Rat) := lo_bits CapPoints.e106797035 (by decide +kernel)
  have hb : logHi 106901328 1024 = (184875349629/10000000000 : Rat) := hi_bits CapPoints.e106901328 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b477 : blockOK 1024 106901328 107005723 = true := by
  have ha : logLo 106901328 1024 = (189305426411733/10240000000000 : Rat) := lo_bits CapPoints.e106901328 (by decide +kernel)
  have hb : logHi 107005723 1024 = (1479111101279/80000000000 : Rat) := hi_bits CapPoints.e107005723 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b478 : blockOK 1024 107005723 107110220 = true := by
  have ha : logLo 107005723 1024 = (189319289355339/10240000000000 : Rat) := lo_bits CapPoints.e107005723 (by decide +kernel)
  have hb : logHi 107110220 1024 = (591666101361/32000000000 : Rat) := hi_bits CapPoints.e107110220 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b479 : blockOK 1024 107110220 107214819 = true := by
  have ha : logLo 107110220 1024 = (94663110413571/5120000000000 : Rat) := lo_bits CapPoints.e107110220 (by decide +kernel)
  have hb : logHi 107214819 1024 = (2958547115299/160000000000 : Rat) := hi_bits CapPoints.e107214819 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b480 : blockOK 1024 107214819 107319520 = true := by
  have ha : logLo 107214819 1024 = (47335020942687/2560000000000 : Rat) := lo_bits CapPoints.e107214819 (by decide +kernel)
  have hb : logHi 107319520 1024 = (1479327709773/80000000000 : Rat) := hi_bits CapPoints.e107319520 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b481 : blockOK 1024 107319520 107424324 = true := by
  have ha : logLo 107319520 1024 = (189347015242551/10240000000000 : Rat) := lo_bits CapPoints.e107319520 (by decide +kernel)
  have hb : logHi 107424324 1024 = (73971800701/4000000000 : Rat) := hi_bits CapPoints.e107424324 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b482 : blockOK 1024 107424324 107529230 = true := by
  have ha : logLo 107424324 1024 = (189360878186157/10240000000000 : Rat) := lo_bits CapPoints.e107424324 (by decide +kernel)
  have hb : logHi 107529230 1024 = (2958980332287/160000000000 : Rat) := hi_bits CapPoints.e107529230 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b483 : blockOK 1024 107529230 107634239 = true := by
  have ha : logLo 107529230 1024 = (4734195241449/256000000000 : Rat) := lo_bits CapPoints.e107529230 (by decide +kernel)
  have hb : logHi 107634239 1024 = (1479544318267/80000000000 : Rat) := hi_bits CapPoints.e107634239 (by decide +kernel)
  have hd := mkBD_endpoints (x := 683) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101050162982) (cap := 1538852950088) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N683
end W03Uniform.Budgets
