import BudgetBridge
import WeightData
import RemainderBits
import Ces684
import Ces685
import Ces686
import Ces687
import Ces688
import Ces689
import Ces690
namespace W03Uniform.Budgets
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
namespace N684
def base : BD := ⟨684, (6855955/262144 : Rat), (27423821/1048576 : Rat), (66840182596329/10240000000000 : Rat), (261121539517/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (2669330914885404466379200736081570618340427787001949180966154541015421742546780156637820782848229787451569761911286814541588816696020964290692063168604090178481482349302954991728351888915669475212835243973498795972245450814120909485435538677083774673578213218039119430339578991876557247571833686901665027439/538925228077839776910134727342186889929858334902183189144129609611057882058026755290339379993315137743856669749669128629185330616515050598810183448825574715784243538094062115733995383052962694183757844138618878419863294211429451583779882958617597946138238114369485577175145241686219269579033600000000000000 : Rat)⟩
def anchor := endpoints base 0 (2961363025721/160000000000 : Rat)
theorem core_eq : coreData 684 = base := by
  unfold coreData
  simp only [show 684 < NP by decide, ite_true, C684.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101106952620 + excess anchor 101106952620 ≤ 1539696150399 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1539696150399+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b484 : blockOK 1024 107634239 107739350 = true := by
  have ha : logLo 107634239 1024 = (189374741129763/10240000000000 : Rat) := lo_bits CapPoints.e107634239 (by decide +kernel)
  have hb : logHi 107739350 1024 = (739826311257/40000000000 : Rat) := hi_bits CapPoints.e107739350 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b485 : blockOK 1024 107739350 107844564 = true := by
  have ha : logLo 107739350 1024 = (189388604073369/10240000000000 : Rat) := lo_bits CapPoints.e107739350 (by decide +kernel)
  have hb : logHi 107844564 1024 = (118376541971/6400000000 : Rat) := hi_bits CapPoints.e107844564 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b486 : blockOK 1024 107844564 107949880 = true := by
  have ha : logLo 107844564 1024 = (47348883886293/2560000000000 : Rat) := lo_bits CapPoints.e107844564 (by decide +kernel)
  have hb : logHi 107949880 1024 = (2959630157769/160000000000 : Rat) := hi_bits CapPoints.e107949880 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b487 : blockOK 1024 107949880 108055299 = true := by
  have ha : logLo 107949880 1024 = (94704699244389/5120000000000 : Rat) := lo_bits CapPoints.e107949880 (by decide +kernel)
  have hb : logHi 108055299 1024 = (46245913469/2500000000 : Rat) := hi_bits CapPoints.e108055299 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b488 : blockOK 1024 108055299 108160821 = true := by
  have ha : logLo 108055299 1024 = (189416329960581/10240000000000 : Rat) := lo_bits CapPoints.e108055299 (by decide +kernel)
  have hb : logHi 108160821 1024 = (295995507051/16000000000 : Rat) := hi_bits CapPoints.e108160821 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b489 : blockOK 1024 108160821 108266446 = true := by
  have ha : logLo 108160821 1024 = (189430192904187/10240000000000 : Rat) := lo_bits CapPoints.e108160821 (by decide +kernel)
  have hb : logHi 108266446 1024 = (2960063374757/160000000000 : Rat) := hi_bits CapPoints.e108266446 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b490 : blockOK 1024 108266446 108372174 = true := by
  have ha : logLo 108266446 1024 = (18943712437599/1024000000000 : Rat) := lo_bits CapPoints.e108266446 (by decide +kernel)
  have hb : logHi 108372174 1024 = (2960279983251/160000000000 : Rat) := hi_bits CapPoints.e108372174 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b491 : blockOK 1024 108372174 108478006 = true := by
  have ha : logLo 108372174 1024 = (47362746829899/2560000000000 : Rat) := lo_bits CapPoints.e108372174 (by decide +kernel)
  have hb : logHi 108478006 1024 = (1480194143749/80000000000 : Rat) := hi_bits CapPoints.e108478006 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b492 : blockOK 1024 108478006 108583941 = true := by
  have ha : logLo 108478006 1024 = (189457918791399/10240000000000 : Rat) := lo_bits CapPoints.e108478006 (by decide +kernel)
  have hb : logHi 108583941 1024 = (592099318349/32000000000 : Rat) := hi_bits CapPoints.e108583941 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b493 : blockOK 1024 108583941 108689980 = true := by
  have ha : logLo 108583941 1024 = (94732425131601/5120000000000 : Rat) := lo_bits CapPoints.e108583941 (by decide +kernel)
  have hb : logHi 108689980 1024 = (2960713200239/160000000000 : Rat) := hi_bits CapPoints.e108689980 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b494 : blockOK 1024 108689980 108796122 = true := by
  have ha : logLo 108689980 1024 = (23684839150851/1280000000000 : Rat) := lo_bits CapPoints.e108689980 (by decide +kernel)
  have hb : logHi 108796122 1024 = (1480410752243/80000000000 : Rat) := hi_bits CapPoints.e108796122 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b495 : blockOK 1024 108796122 108902368 = true := by
  have ha : logLo 108796122 1024 = (189485644678611/10240000000000 : Rat) := lo_bits CapPoints.e108796122 (by decide +kernel)
  have hb : logHi 108902368 1024 = (148051905649/8000000000 : Rat) := hi_bits CapPoints.e108902368 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b496 : blockOK 1024 108902368 109008717 = true := by
  have ha : logLo 108902368 1024 = (189499507622217/10240000000000 : Rat) := lo_bits CapPoints.e108902368 (by decide +kernel)
  have hb : logHi 109008717 1024 = (2961146417227/160000000000 : Rat) := hi_bits CapPoints.e109008717 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b497 : blockOK 1024 109008717 109115170 = true := by
  have ha : logLo 109008717 1024 = (9475321954701/512000000000 : Rat) := lo_bits CapPoints.e109008717 (by decide +kernel)
  have hb : logHi 109115170 1024 = (2961363025721/160000000000 : Rat) := hi_bits CapPoints.e109115170 (by decide +kernel)
  have hd := mkBD_endpoints (x := 684) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101106952620) (cap := 1539696150399) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N684
namespace N685
def base : BD := ⟨685, (6860965/262144 : Rat), (27443861/1048576 : Rat), (33430488505869/5120000000000 : Rat), (1044811070809/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (333765919113889222952936001421053931432100933903510802223794357426637040928762790807576437761371707691633434334999599662886344996527922753805148591373470160636814206959968248008772222409685492686133341747810210007918520049547050244079314287189702281845916287474689539505302537159748004779056202358838911133/67365653509729972113766840917773361241232291862772898643016201201382235257253344411292422499164392217982083718708641078648166327064381324851272931103196839473030442261757764466749422881620336772969730517327359802482911776428681447972485369827199743267279764296185697146893155210777408697379200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2963529110661/160000000000 : Rat)
theorem core_eq : coreData 685 = base := by
  unfold coreData
  simp only [show 685 < NP by decide, ite_true, C685.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101178950920 + excess anchor 101178950920 ≤ 1540710123394 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1540710123394+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b498 : blockOK 1024 109115170 109221727 = true := by
  have ha : logLo 109115170 1024 = (94760151018813/5120000000000 : Rat) := lo_bits CapPoints.e109115170 (by decide +kernel)
  have hb : logHi 109221727 1024 = (185091958123/10000000000 : Rat) := hi_bits CapPoints.e109221727 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b499 : blockOK 1024 109221727 109328388 = true := by
  have ha : logLo 109221727 1024 = (189527233509429/10240000000000 : Rat) := lo_bits CapPoints.e109221727 (by decide +kernel)
  have hb : logHi 109328388 1024 = (592315926843/32000000000 : Rat) := hi_bits CapPoints.e109328388 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b500 : blockOK 1024 109328388 109435154 = true := by
  have ha : logLo 109328388 1024 = (11845885311327/640000000000 : Rat) := lo_bits CapPoints.e109328388 (by decide +kernel)
  have hb : logHi 109435154 1024 = (2961796242709/160000000000 : Rat) := hi_bits CapPoints.e109435154 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b501 : blockOK 1024 109435154 109542024 = true := by
  have ha : logLo 109435154 1024 = (94774013962419/5120000000000 : Rat) := lo_bits CapPoints.e109435154 (by decide +kernel)
  have hb : logHi 109542024 1024 = (740476136739/40000000000 : Rat) := hi_bits CapPoints.e109542024 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b502 : blockOK 1024 109542024 109648998 = true := by
  have ha : logLo 109542024 1024 = (189554959396641/10240000000000 : Rat) := lo_bits CapPoints.e109542024 (by decide +kernel)
  have hb : logHi 109648998 1024 = (59242423109/3200000000 : Rat) := hi_bits CapPoints.e109648998 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b503 : blockOK 1024 109648998 109756077 = true := by
  have ha : logLo 109648998 1024 = (189568822340247/10240000000000 : Rat) := lo_bits CapPoints.e109648998 (by decide +kernel)
  have hb : logHi 109756077 1024 = (2962229459697/160000000000 : Rat) := hi_bits CapPoints.e109756077 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b504 : blockOK 1024 109756077 109863260 = true := by
  have ha : logLo 109756077 1024 = (3791515076241/204800000000 : Rat) := lo_bits CapPoints.e109756077 (by decide +kernel)
  have hb : logHi 109863260 1024 = (2962446068191/160000000000 : Rat) := hi_bits CapPoints.e109863260 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b505 : blockOK 1024 109863260 109970548 = true := by
  have ha : logLo 109863260 1024 = (23698702094457/1280000000000 : Rat) := lo_bits CapPoints.e109863260 (by decide +kernel)
  have hb : logHi 109970548 1024 = (1481277186219/80000000000 : Rat) := hi_bits CapPoints.e109970548 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b506 : blockOK 1024 109970548 110077941 = true := by
  have ha : logLo 109970548 1024 = (189596548227459/10240000000000 : Rat) := lo_bits CapPoints.e109970548 (by decide +kernel)
  have hb : logHi 110077941 1024 = (740692745233/40000000000 : Rat) := hi_bits CapPoints.e110077941 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b507 : blockOK 1024 110077941 110185438 = true := by
  have ha : logLo 110077941 1024 = (37922082234213/2048000000000 : Rat) := lo_bits CapPoints.e110077941 (by decide +kernel)
  have hb : logHi 110185438 1024 = (2962879285179/160000000000 : Rat) := hi_bits CapPoints.e110185438 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b508 : blockOK 1024 110185438 110293040 = true := by
  have ha : logLo 110185438 1024 = (47404335660717/2560000000000 : Rat) := lo_bits CapPoints.e110185438 (by decide +kernel)
  have hb : logHi 110293040 1024 = (1481493794713/80000000000 : Rat) := hi_bits CapPoints.e110293040 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b509 : blockOK 1024 110293040 110400748 = true := by
  have ha : logLo 110293040 1024 = (189624274114671/10240000000000 : Rat) := lo_bits CapPoints.e110293040 (by decide +kernel)
  have hb : logHi 110400748 1024 = (18520026237/1000000000 : Rat) := hi_bits CapPoints.e110400748 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b510 : blockOK 1024 110400748 110508561 = true := by
  have ha : logLo 110400748 1024 = (189638137058277/10240000000000 : Rat) := lo_bits CapPoints.e110400748 (by decide +kernel)
  have hb : logHi 110508561 1024 = (2963312502167/160000000000 : Rat) := hi_bits CapPoints.e110508561 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b511 : blockOK 1024 110508561 110616479 = true := by
  have ha : logLo 110508561 1024 = (1185281678313/64000000000 : Rat) := lo_bits CapPoints.e110508561 (by decide +kernel)
  have hb : logHi 110616479 1024 = (2963529110661/160000000000 : Rat) := hi_bits CapPoints.e110616479 (by decide +kernel)
  have hd := mkBD_endpoints (x := 685) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101178950920) (cap := 1540710123394) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N685
namespace N686
def base : BD := ⟨686, (6865971/262144 : Rat), (27463885/1048576 : Rat), (4179677497209/640000000000 : Rat), (1045027679303/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1335460734480035880875222501526936432617327718129114542705493040336292636062130145853329695624230861285297903180958769066171713222935636885474531599218684605319351152593316897838156607574223818363296004867439304112078054946193125792326075898304544557072700196489679054392014414597137736909126629746454509657/269462614038919888455067363671093444964929167451091594572064804805528941029013377645169689996657568871928334874834564314592665308257525299405091724412787357892121769047031057866997691526481347091878922069309439209931647105714725791889941479308798973069119057184742788587572620843109634789516800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1482793445677/80000000000 : Rat)
theorem core_eq : coreData 686 = base := by
  unfold coreData
  simp only [show 686 < NP by decide, ite_true, C686.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101235722095 + excess anchor 101235722095 ≤ 1541552796426 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1541552796426+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b512 : blockOK 1024 110616479 110724502 = true := by
  have ha : logLo 110616479 1024 = (94829465736843/5120000000000 : Rat) := lo_bits CapPoints.e110616479 (by decide +kernel)
  have hb : logHi 110724502 1024 = (740909353727/40000000000 : Rat) := hi_bits CapPoints.e110724502 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b513 : blockOK 1024 110724502 110832631 = true := by
  have ha : logLo 110724502 1024 = (189665862945489/10240000000000 : Rat) := lo_bits CapPoints.e110724502 (by decide +kernel)
  have hb : logHi 110832631 1024 = (1481927011701/80000000000 : Rat) := hi_bits CapPoints.e110832631 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b514 : blockOK 1024 110832631 110940865 = true := by
  have ha : logLo 110832631 1024 = (37935945177819/2048000000000 : Rat) := lo_bits CapPoints.e110832631 (by decide +kernel)
  have hb : logHi 110940865 1024 = (2963962327649/160000000000 : Rat) := hi_bits CapPoints.e110940865 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b515 : blockOK 1024 110940865 111049205 = true := by
  have ha : logLo 110940865 1024 = (94843328680449/5120000000000 : Rat) := lo_bits CapPoints.e110940865 (by decide +kernel)
  have hb : logHi 111049205 1024 = (2964178936143/160000000000 : Rat) := hi_bits CapPoints.e111049205 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b516 : blockOK 1024 111049205 111157651 = true := by
  have ha : logLo 111049205 1024 = (23712565038063/1280000000000 : Rat) := lo_bits CapPoints.e111049205 (by decide +kernel)
  have hb : logHi 111157651 1024 = (296428724039/16000000000 : Rat) := hi_bits CapPoints.e111157651 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b517 : blockOK 1024 111157651 111266203 = true := by
  have ha : logLo 111157651 1024 = (189707451776307/10240000000000 : Rat) := lo_bits CapPoints.e111157651 (by decide +kernel)
  have hb : logHi 111266203 1024 = (2964395544637/160000000000 : Rat) := hi_bits CapPoints.e111266203 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b518 : blockOK 1024 111266203 111374861 = true := by
  have ha : logLo 111266203 1024 = (18971438324811/1024000000000 : Rat) := lo_bits CapPoints.e111266203 (by decide +kernel)
  have hb : logHi 111374861 1024 = (2964612153131/160000000000 : Rat) := hi_bits CapPoints.e111374861 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b519 : blockOK 1024 111374861 111483625 = true := by
  have ha : logLo 111374861 1024 = (47432061547929/2560000000000 : Rat) := lo_bits CapPoints.e111374861 (by decide +kernel)
  have hb : logHi 111483625 1024 = (1482360228689/80000000000 : Rat) := hi_bits CapPoints.e111483625 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b520 : blockOK 1024 111483625 111592495 = true := by
  have ha : logLo 111483625 1024 = (189735177663519/10240000000000 : Rat) := lo_bits CapPoints.e111483625 (by decide +kernel)
  have hb : logHi 111592495 1024 = (185308566617/10000000000 : Rat) := hi_bits CapPoints.e111592495 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b521 : blockOK 1024 111592495 111701472 = true := by
  have ha : logLo 111592495 1024 = (1517992324857/81920000000 : Rat) := lo_bits CapPoints.e111592495 (by decide +kernel)
  have hb : logHi 111701472 1024 = (2965045370119/160000000000 : Rat) := hi_bits CapPoints.e111701472 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b522 : blockOK 1024 111701472 111810555 = true := by
  have ha : logLo 111701472 1024 = (11859748254933/640000000000 : Rat) := lo_bits CapPoints.e111701472 (by decide +kernel)
  have hb : logHi 111810555 1024 = (2965261978613/160000000000 : Rat) := hi_bits CapPoints.e111810555 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b523 : blockOK 1024 111810555 111919744 = true := by
  have ha : logLo 111810555 1024 = (94884917511267/5120000000000 : Rat) := lo_bits CapPoints.e111810555 (by decide +kernel)
  have hb : logHi 111919744 1024 = (148268514143/8000000000 : Rat) := hi_bits CapPoints.e111919744 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b524 : blockOK 1024 111919744 112029040 = true := by
  have ha : logLo 111919744 1024 = (189776766494337/10240000000000 : Rat) := lo_bits CapPoints.e111919744 (by decide +kernel)
  have hb : logHi 112029040 1024 = (1482793445677/80000000000 : Rat) := hi_bits CapPoints.e112029040 (by decide +kernel)
  have hd := mkBD_endpoints (x := 686) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101235722095) (cap := 1541552796426) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N686
namespace N687
def base : BD := ⟨687, (27483895/1048576 : Rat), (3435487/131072 : Rat), (1337774057979/204800000000 : Rat), (1045244287797/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (166982079573244679343115107023520562850621737696056323598751803492068414216235901255096234157621226821024947795920037860713065002070812492984889049083829519351033270430807457112429944721487778172204651071529612412677282833045496891974900834347534730721603719414699840680734138466077773279604756468143553629/33682826754864986056883420458886680620616145931386449321508100600691117628626672205646211249582196108991041859354320539324083163532190662425636465551598419736515221130878882233374711440810168386484865258663679901241455888214340723986242684913599871633639882148092848573446577605388704348689600000000000000 : Rat)⟩
def anchor := endpoints base 0 (1483876488147/80000000000 : Rat)
theorem core_eq : coreData 687 = base := by
  unfold coreData
  simp only [show 687 < NP by decide, ite_true, C687.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101292484700 + excess anchor 101292484700 ≤ 1542395236182 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1542395236182+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b525 : blockOK 1024 112029040 112138443 = true := by
  have ha : logLo 112029040 1024 = (189790629437943/10240000000000 : Rat) := lo_bits CapPoints.e112029040 (by decide +kernel)
  have hb : logHi 112138443 1024 = (2965695195601/160000000000 : Rat) := hi_bits CapPoints.e112138443 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b526 : blockOK 1024 112138443 112247953 = true := by
  have ha : logLo 112138443 1024 = (94898780454873/5120000000000 : Rat) := lo_bits CapPoints.e112138443 (by decide +kernel)
  have hb : logHi 112247953 1024 = (370725437481/20000000000 : Rat) := hi_bits CapPoints.e112247953 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b527 : blockOK 1024 112247953 112357570 = true := by
  have ha : logLo 112247953 1024 = (189804492381549/10240000000000 : Rat) := lo_bits CapPoints.e112247953 (by decide +kernel)
  have hb : logHi 112357570 1024 = (1483010054171/80000000000 : Rat) := hi_bits CapPoints.e112357570 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b528 : blockOK 1024 112357570 112467294 = true := by
  have ha : logLo 112357570 1024 = (37963671065031/2048000000000 : Rat) := lo_bits CapPoints.e112357570 (by decide +kernel)
  have hb : logHi 112467294 1024 = (2966128412589/160000000000 : Rat) := hi_bits CapPoints.e112467294 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b529 : blockOK 1024 112467294 112577125 = true := by
  have ha : logLo 112467294 1024 = (94912643398479/5120000000000 : Rat) := lo_bits CapPoints.e112467294 (by decide +kernel)
  have hb : logHi 112577125 1024 = (2966345021083/160000000000 : Rat) := hi_bits CapPoints.e112577125 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b530 : blockOK 1024 112577125 112687063 = true := by
  have ha : logLo 112577125 1024 = (47459787435141/2560000000000 : Rat) := lo_bits CapPoints.e112577125 (by decide +kernel)
  have hb : logHi 112687063 1024 = (296645332533/16000000000 : Rat) := hi_bits CapPoints.e112687063 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b531 : blockOK 1024 112687063 112797108 = true := by
  have ha : logLo 112687063 1024 = (189846081212367/10240000000000 : Rat) := lo_bits CapPoints.e112687063 (by decide +kernel)
  have hb : logHi 112797108 1024 = (11588554429/625000000 : Rat) := hi_bits CapPoints.e112797108 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b532 : blockOK 1024 112797108 112907261 = true := by
  have ha : logLo 112797108 1024 = (189859944155973/10240000000000 : Rat) := lo_bits CapPoints.e112797108 (by decide +kernel)
  have hb : logHi 112907261 1024 = (2966778238071/160000000000 : Rat) := hi_bits CapPoints.e112907261 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b533 : blockOK 1024 112907261 113017521 = true := by
  have ha : logLo 112907261 1024 = (741667482921/40000000000 : Rat) := lo_bits CapPoints.e112907261 (by decide +kernel)
  have hb : logHi 113017521 1024 = (593398969313/32000000000 : Rat) := hi_bits CapPoints.e113017521 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b534 : blockOK 1024 113017521 113127889 = true := by
  have ha : logLo 113017521 1024 = (94940369285691/5120000000000 : Rat) := lo_bits CapPoints.e113017521 (by decide +kernel)
  have hb : logHi 113127889 1024 = (741775787703/40000000000 : Rat) := hi_bits CapPoints.e113127889 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b535 : blockOK 1024 113127889 113238365 = true := by
  have ha : logLo 113127889 1024 = (37977534008637/2048000000000 : Rat) := lo_bits CapPoints.e113127889 (by decide +kernel)
  have hb : logHi 113238365 1024 = (2967211455059/160000000000 : Rat) := hi_bits CapPoints.e113238365 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b536 : blockOK 1024 113238365 113348949 = true := by
  have ha : logLo 113238365 1024 = (47473650378747/2560000000000 : Rat) := lo_bits CapPoints.e113238365 (by decide +kernel)
  have hb : logHi 113348949 1024 = (2967428063553/160000000000 : Rat) := hi_bits CapPoints.e113348949 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b537 : blockOK 1024 113348949 113459641 = true := by
  have ha : logLo 113348949 1024 = (94954232229297/5120000000000 : Rat) := lo_bits CapPoints.e113348949 (by decide +kernel)
  have hb : logHi 113459641 1024 = (14837681839/800000000 : Rat) := hi_bits CapPoints.e113459641 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b538 : blockOK 1024 113459641 113570441 = true := by
  have ha : logLo 113459641 1024 = (189915395930397/10240000000000 : Rat) := lo_bits CapPoints.e113459641 (by decide +kernel)
  have hb : logHi 113570441 1024 = (1483876488147/80000000000 : Rat) := hi_bits CapPoints.e113570441 (by decide +kernel)
  have hd := mkBD_endpoints (x := 687) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101292484700) (cap := 1542395236182) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N687
namespace N688
def base : BD := ⟨688, (13751945/524288 : Rat), (27503891/1048576 : Rat), (16725641460639/2560000000000 : Rat), (1045460896291/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (10690011102509312803013007213430925977657527047889285263971065096675805357281904029542251565841280864825486797565294657971676921300331674644818276168202749272761428115074653217009936274217164165949447270223141128130966827997065320268051417498967258069069718011796056016857066995412679027555286221997280789131/2155700912311359107640538909368747559719433339608732756576518438444231528232107021161357519973260550975426678998676514516741322466060202395240733795302298863136974152376248462935981532211850776735031376554475513679453176845717806335119531834470391784552952457477942308700580966744877078316134400000000000000 : Rat)⟩
def anchor := endpoints base 0 (1484959530617/80000000000 : Rat)
theorem core_eq : coreData 688 = base := by
  unfold coreData
  simp only [show 688 < NP by decide, ite_true, C688.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101349234804 + excess anchor 101349234804 ≤ 1543237367836 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1543237367836+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b543 : blockOK 1024 114014723 114126065 = true := by
  have ha : logLo 114014723 1024 = (94981958116509/5120000000000 : Rat) := lo_bits CapPoints.e114014723 (by decide +kernel)
  have hb : logHi 114126065 1024 = (2968511106023/160000000000 : Rat) := hi_bits CapPoints.e114126065 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b544 : blockOK 1024 114126065 114237516 = true := by
  have ha : logLo 114126065 1024 = (11873611198539/640000000000 : Rat) := lo_bits CapPoints.e114126065 (by decide +kernel)
  have hb : logHi 114237516 1024 = (296861941027/16000000000 : Rat) := hi_bits CapPoints.e114237516 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b545 : blockOK 1024 114237516 114349076 = true := by
  have ha : logLo 114237516 1024 = (189984710648427/10240000000000 : Rat) := lo_bits CapPoints.e114237516 (by decide +kernel)
  have hb : logHi 114349076 1024 = (742209004691/40000000000 : Rat) := hi_bits CapPoints.e114349076 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b546 : blockOK 1024 114349076 114460745 = true := by
  have ha : logLo 114349076 1024 = (189998573592033/10240000000000 : Rat) := lo_bits CapPoints.e114349076 (by decide +kernel)
  have hb : logHi 114460745 1024 = (2968944323011/160000000000 : Rat) := hi_bits CapPoints.e114460745 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b547 : blockOK 1024 114460745 114572523 = true := by
  have ha : logLo 114460745 1024 = (47501376265959/2560000000000 : Rat) := lo_bits CapPoints.e114460745 (by decide +kernel)
  have hb : logHi 114572523 1024 = (593832186301/32000000000 : Rat) := hi_bits CapPoints.e114572523 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b548 : blockOK 1024 114572523 114684410 = true := by
  have ha : logLo 114572523 1024 = (95009684003721/5120000000000 : Rat) := lo_bits CapPoints.e114572523 (by decide +kernel)
  have hb : logHi 114684410 1024 = (371158654469/20000000000 : Rat) := hi_bits CapPoints.e114684410 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b549 : blockOK 1024 114684410 114796406 = true := by
  have ha : logLo 114684410 1024 = (38005259895849/2048000000000 : Rat) := lo_bits CapPoints.e114684410 (by decide +kernel)
  have hb : logHi 114796406 1024 = (1484742922123/80000000000 : Rat) := hi_bits CapPoints.e114796406 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b550 : blockOK 1024 114796406 114908511 = true := by
  have ha : logLo 114796406 1024 = (190040162422851/10240000000000 : Rat) := lo_bits CapPoints.e114796406 (by decide +kernel)
  have hb : logHi 114908511 1024 = (2969594148493/160000000000 : Rat) := hi_bits CapPoints.e114908511 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b551 : blockOK 1024 114908511 115020726 = true := by
  have ha : logLo 114908511 1024 = (95023546947327/5120000000000 : Rat) := lo_bits CapPoints.e114908511 (by decide +kernel)
  have hb : logHi 115020726 1024 = (148485122637/8000000000 : Rat) := hi_bits CapPoints.e115020726 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b552 : blockOK 1024 115020726 115133050 = true := by
  have ha : logLo 115020726 1024 = (190054025366457/10240000000000 : Rat) := lo_bits CapPoints.e115020726 (by decide +kernel)
  have hb : logHi 115133050 1024 = (1484959530617/80000000000 : Rat) := hi_bits CapPoints.e115133050 (by decide +kernel)
  have hd := mkBD_endpoints (x := 688) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101349234804) (cap := 1543237367836) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N688
namespace N689
def base : BD := ⟨689, (27523871/1048576 : Rat), (860121/32768 : Rat), (33458214393081/5120000000000 : Rat), (209135500957/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (334161248293559159814396448660685868915122489789343799312149232451317313831660007178250495788974617613073518176652450322441736288924478438847530220307019534311207105045400061333742403111776272753580612550527403562573275749302316461469807265692422898343271936184953305703229571190644902320319843481355342883/67365653509729972113766840917773361241232291862772898643016201201382235257253344411292422499164392217982083718708641078648166327064381324851272931103196839473030442261757764466749422881620336772969730517327359802482911776428681447972485369827199743267279764296185697146893155210777408697379200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2971976841927/160000000000 : Rat)
theorem core_eq : coreData 689 = base := by
  unfold coreData
  simp only [show 689 < NP by decide, ite_true, C689.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101405975022 + excess anchor 101405975022 ≤ 1544079241171 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1544079241171+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b561 : blockOK 1024 116035604 116148920 = true := by
  have ha : logLo 116035604 1024 = (23768016812487/1280000000000 : Rat) := lo_bits CapPoints.e116035604 (by decide +kernel)
  have hb : logHi 116148920 1024 = (594265403289/32000000000 : Rat) := hi_bits CapPoints.e116148920 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101405975022) (cap := 1544079241171) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b562 : blockOK 1024 116148920 116262346 = true := by
  have ha : logLo 116148920 1024 = (95078998721751/5120000000000 : Rat) := lo_bits CapPoints.e116148920 (by decide +kernel)
  have hb : logHi 116262346 1024 = (742858830173/40000000000 : Rat) := hi_bits CapPoints.e116262346 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101405975022) (cap := 1544079241171) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b563 : blockOK 1024 116262346 116375883 = true := by
  have ha : logLo 116262346 1024 = (38032985783061/2048000000000 : Rat) := lo_bits CapPoints.e116262346 (by decide +kernel)
  have hb : logHi 116375883 1024 = (1485825964593/80000000000 : Rat) := hi_bits CapPoints.e116375883 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101405975022) (cap := 1544079241171) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b564 : blockOK 1024 116375883 116489531 = true := by
  have ha : logLo 116375883 1024 = (190178791858911/10240000000000 : Rat) := lo_bits CapPoints.e116375883 (by decide +kernel)
  have hb : logHi 116489531 1024 = (2971760233433/160000000000 : Rat) := hi_bits CapPoints.e116489531 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101405975022) (cap := 1544079241171) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b565 : blockOK 1024 116489531 116603290 = true := by
  have ha : logLo 116489531 1024 = (95092861665357/5120000000000 : Rat) := lo_bits CapPoints.e116489531 (by decide +kernel)
  have hb : logHi 116603290 1024 = (2971976841927/160000000000 : Rat) := hi_bits CapPoints.e116603290 (by decide +kernel)
  have hd := mkBD_endpoints (x := 689) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101405975022) (cap := 1544079241171) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N689
namespace N690
def base : BD := ⟨690, (13771919/524288 : Rat), (27543839/1048576 : Rat), (8366286466221/1280000000000 : Rat), (1045894113279/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1337037457649706069330195079221218659973344692174470274068195610083393874078066975399830576994895562185897634201584008103963239409743769761555383802705587298066508326251920233925700878796282169776933146578720161474841664815082247525462544555920943219895824874256524353023903818546875804666446901706470292907/269462614038919888455067363671093444964929167451091594572064804805528941029013377645169689996657568871928334874834564314592665308257525299405091724412787357892121769047031057866997691526481347091878922069309439209931647105714725791889941479308798973069119057184742788587572620843109634789516800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2974142926867/160000000000 : Rat)
theorem core_eq : coreData 690 = base := by
  unfold coreData
  simp only [show 690 < NP by decide, ite_true, C690.cesaro]
  unfold base
  congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positive_k : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weight_ok : wListOK anchor = true := by
  rw [ok_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem ceiling_cost : 8*101462705353 + excess anchor 101462705353 ≤ 1544920856138 := by
  rw [excess_entries, slice_entries anchor.x (by decide), WeightData.table_eq]
  decide +kernel
theorem budget_room : ((1544920856138+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat) := by decide +kernel
theorem b578 : blockOK 1024 117977093 118092305 = true := by
  have ha : logLo 117977093 1024 = (190317421294971/10240000000000 : Rat) := lo_bits CapPoints.e117977093 (by decide +kernel)
  have hb : logHi 118092305 1024 = (2973926318373/160000000000 : Rat) := hi_bits CapPoints.e118092305 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101462705353) (cap := 1544920856138) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
theorem b579 : blockOK 1024 118092305 118207629 = true := by
  have ha : logLo 118092305 1024 = (95162176383387/5120000000000 : Rat) := lo_bits CapPoints.e118092305 (by decide +kernel)
  have hb : logHi 118207629 1024 = (2974142926867/160000000000 : Rat) := hi_bits CapPoints.e118207629 (by decide +kernel)
  have hd := mkBD_endpoints (x := 690) ha hb (by decide +kernel)
  rw [core_eq] at hd
  exact via_cap (t := 101462705353) (cap := 1544920856138) anchor hd (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel) (by decide +kernel)
    (by decide) weight_ok positive_k ceiling_cost budget_room
end N690
end W03Uniform.Budgets
