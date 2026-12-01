import SieveBridge
import C11Sum606
namespace FM06.C11.N606
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨606, (25812865/1048576 : Rat), (12906433/524288 : Rat), (13121276123079/2048000000000 : Rat), (512604001051/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (123018290256352112937104472458713935504778979214568425042609468757568150836596871412203573838571705673539668901389315203919384537757159121131326683786651999887210038789681727460286591391772658188093827670499878172924906485569648389134572622215800152430491942377288659/25461055363524115670339163539211943977819069341057350000144211167515645890422595720321307999742897030915055191443688749409709575424138827679173668859467954895198418179985258721388397896273533721130634077241877143060392767693930442773437390036052323832320000000000000 : Rat)⟩
def anchor := endpoints base 0 (2787643013533/160000000000 : Rat)
theorem core_eq : coreData 606 = base := by
  unfold coreData; simp only [show 606<NP by decide,ite_true,Sum606.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1454796842263+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,428422098934), (3,280462590582), (5,175660220762), (7,150674071287), (11,122771752823), (13,113912871579), (17,101131393005), (19,96314292242), (23,88645561785), (29,80275828501), (31,78042548451), (37,72467320519), (41,69449794128), (43,68102068328), (47,65667948661), (53,62541362078), (59,59903014089), (61,59107459399), (67,56944181174), (71,55652208579), (73,55046401964), (79,53364870096), (83,52345040829), (89,50943766921), (97,49276543675), (101,48514547874), (103,48154403503), (107,47452972405), (109,47119275846), (113,46475863799), (127,44454698228), (131,43934924051), (137,43198403160), (139,42964673913), (149,41854120008), (151,41643678375), (157,41041871038), (163,40466857498), (167,40105306762), (173,39576282549), (179,39077922560), (181,38918359512), (191,38144829079), (193,37999194370), (197,37712128635), (199,37570619394), (211,36761336234), (223,36014859477), (227,35780014207), (229,35663966559), (233,35439081203), (239,35105774859), (241,34999324161), (251,34478327851), (257,34178732349), (263,33889550759), (269,33605858651), (271,33513980521), (277,33246242391), (281,33071938612), (283,32983273050), (293,32565518468), (307,32010506592), (311,31858906292), (313,31785967349), (317,31636668970), (331,31136767465), (337,30929492024), (347,30599283965), (349,30536845669), (353,30408278128), (359,30219744623), (367,29973536653), (373,29794886778), (379,29622886922), (383,29506348004), (389,29337701748), (397,29118792841), (401,29015053238), (409,28800884192), (419,28548554126), (421,28498615352), (431,28251441300), (433,28202496465), (439,28061083937), (443,27964591455), (449,27825441570), (457,27644890542), (461,27559904288), (463,27513151328), (467,27424502559), (479,27170520274), (487,27002149315), (491,26920883961), (499,26759698442), (503,26684190686), (509,26565072686), (521,26338428102), (523,26299524466), (541,25971232390), (547,25866335940), (557,25691720912), (563,25588804677), (569,25490977879), (571,25454139133), (577,25357218589), (587,25197134541), (593,25101927377), (599,25007333467), (601,24975935836)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 36314997≤q) (hi : q<36850598) :
    sumDiv q (wList anchor) 0 ≤ 1454796842263 ∨ Ankeny.Checker.checkGen q 606=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88645561785 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1209≤k ∧ k≤1227 := by omega
  let j : Fin 19 := ⟨k-1209,by omega⟩
  have tab : ∀ i : Fin 19, let z := 30030*(i.val+1209);
      (decide (z < 36314997) || decide (36850598 ≤ z) || decide (sumDiv z ws 0 ≤ 1454796842263))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1209=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b81 : blockOK 1024 36314997 36350460 = true := by
  have ha : logLo 36314997 1024 = (44562432221487/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25716 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36350460 1024 = (2785476928593/160000000000 : Rat) := hi_bits (certified_bits _ _ 25718 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b82 : blockOK 1024 36350460 36385958 = true := by
  have ha : logLo 36350460 1024 = (89131795914777/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25718 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36385958 1024 = (69639630821/4000000000 : Rat) := hi_bits (certified_bits _ _ 25719 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b83 : blockOK 1024 36385958 36421491 = true := by
  have ha : logLo 36385958 1024 = (178270523301357/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25719 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36421491 1024 = (1392900920667/80000000000 : Rat) := hi_bits (certified_bits _ _ 25721 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b84 : blockOK 1024 36421491 36457058 = true := by
  have ha : logLo 36421491 1024 = (178284386244963/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25721 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36457058 1024 = (2785910145581/160000000000 : Rat) := hi_bits (certified_bits _ _ 25722 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b85 : blockOK 1024 36457058 36492660 = true := by
  have ha : logLo 36457058 1024 = (89145658858383/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25722 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36492660 1024 = (111445070163/6400000000 : Rat) := hi_bits (certified_bits _ _ 25724 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b86 : blockOK 1024 36492660 36528297 = true := by
  have ha : logLo 36492660 1024 = (44576295165093/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25724 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36528297 1024 = (1393117529161/80000000000 : Rat) := hi_bits (certified_bits _ _ 25725 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b87 : blockOK 1024 36528297 36563969 = true := by
  have ha : logLo 36528297 1024 = (7132484485287/409600000000 : Rat) := lo_bits (certified_bits _ _ 25725 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36563969 1024 = (2786343362569/160000000000 : Rat) := hi_bits (certified_bits _ _ 25726 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b88 : blockOK 1024 36563969 36599676 = true := by
  have ha : logLo 36563969 1024 = (89159521801989/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25726 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36599676 1024 = (2786559971063/160000000000 : Rat) := hi_bits (certified_bits _ _ 25728 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b89 : blockOK 1024 36599676 36635417 = true := by
  have ha : logLo 36599676 1024 = (1393225832403/80000000000 : Rat) := lo_bits (certified_bits _ _ 25728 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36635417 1024 = (278666827531/16000000000 : Rat) := hi_bits (certified_bits _ _ 25729 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b90 : blockOK 1024 36635417 36671193 = true := by
  have ha : logLo 36635417 1024 = (178339838019387/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25729 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36671193 1024 = (696721220951/40000000000 : Rat) := hi_bits (certified_bits _ _ 25731 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b91 : blockOK 1024 36671193 36707004 = true := by
  have ha : logLo 36671193 1024 = (178353700962993/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25731 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36707004 1024 = (2786993188051/160000000000 : Rat) := hi_bits (certified_bits _ _ 25732 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b92 : blockOK 1024 36707004 36742850 = true := by
  have ha : logLo 36707004 1024 = (44590158108699/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25732 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36742850 1024 = (557441959309/32000000000 : Rat) := hi_bits (certified_bits _ _ 25734 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b93 : blockOK 1024 36742850 36778731 = true := by
  have ha : logLo 36742850 1024 = (89187247689201/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25734 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36778731 1024 = (348414762599/20000000000 : Rat) := hi_bits (certified_bits _ _ 25735 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b94 : blockOK 1024 36778731 36814647 = true := by
  have ha : logLo 36778731 1024 = (35676285370041/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25735 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36814647 1024 = (2787426405039/160000000000 : Rat) := hi_bits (certified_bits _ _ 25736 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b95 : blockOK 1024 36814647 36850598 = true := by
  have ha : logLo 36814647 1024 = (22298544790251/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25736 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36850598 1024 = (2787643013533/160000000000 : Rat) := hi_bits (certified_bits _ _ 25738 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=606) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N606
