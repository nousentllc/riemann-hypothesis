import SieveBridge
import C11Sum609
namespace FM06.C11.N609
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨609, (3234585/131072 : Rat), (25876681/1048576 : Rat), (256464456711/40000000000 : Rat), (1025966131831/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (18687012538335816484511561272216169848572920414282028493382894661302648632072916951875549959796889478329363154856862563960896253077527282631565668922681732866839175856109874788339471692912636997010733890998381974859848523131473460439586472111436553005935671970222301597/3863715151414784552973968067075412498634043772505452862521884044670499263871628900558758488960984624441359625301579767722923428070613067100314604249424262155346359958812763010970689380759508742181573721221454856459414602497553944690869123937970940141554560000000000000 : Rat)⟩
def anchor := endpoints base 0 (1397233090547/80000000000 : Rat)
theorem core_eq : coreData 609 = base := by
  unfold coreData; simp only [show 609<NP by decide,ite_true,Sum609.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1460806490475+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,429217109112), (3,280982811404), (5,175989107920), (7,150957861605), (11,123005823792), (13,114131342032), (17,101327548697), (19,96502106756), (23,88820198395), (29,80436217213), (31,78199167607), (37,72614576076), (41,69592021066), (43,68242055070), (47,65803904927), (53,62672173863), (59,60029505266), (61,59232656341), (67,57065857767), (71,55771793374), (73,55165007076), (79,53480764239), (83,52459294951), (89,51055772937), (97,49385883682), (101,48622673812), (103,48261952651), (107,47559407957), (109,47225179941), (113,46580745657), (127,44556381102), (131,44035786428), (137,43298103036), (139,43064004237), (149,41951702646), (151,41740930775), (157,41138176052), (163,40562260878), (167,40200140764), (173,39670288722), (179,39171146678), (181,39011332682), (191,38236591954), (193,38090728433), (197,37803212757), (199,37661482233), (211,36850934057), (223,36103290562), (227,35868077636), (229,35751848641), (233,35526610671), (239,35192784091), (241,35086166442), (251,34564355607), (257,34264291913), (263,33974658041), (269,33690523419), (271,33598501690), (277,33330344245), (281,33155767523), (283,33066964053), (293,32648555294), (307,32092674526), (311,31940836589), (313,31867782720), (317,31718250753), (331,31217565781), (337,31009965801), (347,30679239210), (349,30616702250), (353,30487933008), (359,30299103432), (367,30052508988), (373,29873578187), (379,29701307007), (383,29584585217), (389,29415673416), (397,29196419484), (401,29092515428), (409,28878009476), (419,28625280346), (421,28575262661), (431,28327698343), (433,28278676284), (439,28137039735), (443,28040395160), (449,27901025080), (457,27720187898), (461,27635066065), (463,27588239554), (467,27499450448), (479,27245064514), (487,27076426491), (491,26995031842), (499,26833589979), (503,26757961308), (509,26638654004), (521,26411647719), (523,26372682304), (541,26043865912), (547,25938801477), (557,25763907165), (563,25660826204), (569,25562842082), (571,25525944893), (577,25428868516), (587,25268527137), (593,25173166955), (599,25078421024), (601,25046972937), (607,24953022767)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 37908597≤q) (hi : q<38467703) :
    sumDiv q (wList anchor) 0 ≤ 1460806490475 ∨ Ankeny.Checker.checkGen q 609=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88820198395 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  obtain ⟨k,rfl⟩ := d510510
  have hk : 74≤k ∧ k≤75 := by omega
  let j : Fin 2 := ⟨k-74,by omega⟩
  have tab : ∀ i : Fin 2, let z := 510510*(i.val+74);
      (decide (z < 37908597) || decide (38467703 ≤ z) || decide (sumDiv z ws 0 ≤ 1460806490475))=true := by decide +kernel
  have test := tab j
  have eq : j.val+74=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b125 : blockOK 1024 37908597 37945617 = true := by
  have ha : logLo 37908597 1024 = (8934667154067/512000000000 : Rat) := lo_bits (certified_bits _ _ 25780 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37945617 1024 = (1396150048077/80000000000 : Rat) := hi_bits (certified_bits _ _ 25781 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b126 : blockOK 1024 37945617 37982673 = true := by
  have ha : logLo 37945617 1024 = (178700274553143/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25781 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37982673 1024 = (349064588081/20000000000 : Rat) := hi_bits (certified_bits _ _ 25783 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b127 : blockOK 1024 37982673 38019765 = true := by
  have ha : logLo 37982673 1024 = (178714137496749/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25783 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38019765 1024 = (558525001779/32000000000 : Rat) := hi_bits (certified_bits _ _ 25784 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b128 : blockOK 1024 38019765 38056893 = true := by
  have ha : logLo 38019765 1024 = (22340133621069/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25784 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38056893 1024 = (2792841617389/160000000000 : Rat) := hi_bits (certified_bits _ _ 25786 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b129 : blockOK 1024 38056893 38094057 = true := by
  have ha : logLo 38056893 1024 = (89367465956079/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25786 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38094057 1024 = (698237480409/40000000000 : Rat) := hi_bits (certified_bits _ _ 25787 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b130 : blockOK 1024 38094057 38131258 = true := by
  have ha : logLo 38094057 1024 = (178741863383961/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25787 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38131258 1024 = (2793058225883/160000000000 : Rat) := hi_bits (certified_bits _ _ 25788 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b131 : blockOK 1024 38131258 38168495 = true := by
  have ha : logLo 38131258 1024 = (44687198713941/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25788 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38168495 1024 = (2793274834377/160000000000 : Rat) := hi_bits (certified_bits _ _ 25790 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b132 : blockOK 1024 38168495 38205768 = true := by
  have ha : logLo 38168495 1024 = (17876265779937/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25790 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38205768 1024 = (43646611541/2500000000 : Rat) := hi_bits (certified_bits _ _ 25791 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b133 : blockOK 1024 38205768 38243078 = true := by
  have ha : logLo 38205768 1024 = (178769589271173/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25791 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38243078 1024 = (1396799873559/80000000000 : Rat) := hi_bits (certified_bits _ _ 25793 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b134 : blockOK 1024 38243078 38280424 = true := by
  have ha : logLo 38243078 1024 = (178783452214779/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25793 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38280424 1024 = (558741610273/32000000000 : Rat) := hi_bits (certified_bits _ _ 25794 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b135 : blockOK 1024 38280424 38317807 = true := by
  have ha : logLo 38280424 1024 = (89395191843291/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25794 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38317807 1024 = (2793924659859/160000000000 : Rat) := hi_bits (certified_bits _ _ 25796 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b136 : blockOK 1024 38317807 38355226 = true := by
  have ha : logLo 38317807 1024 = (44701061657547/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25796 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38355226 1024 = (1397016482053/80000000000 : Rat) := hi_bits (certified_bits _ _ 25797 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b137 : blockOK 1024 38355226 38392682 = true := by
  have ha : logLo 38355226 1024 = (178811178101991/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25797 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38392682 1024 = (2794141268353/160000000000 : Rat) := hi_bits (certified_bits _ _ 25798 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b138 : blockOK 1024 38392682 38430174 = true := by
  have ha : logLo 38392682 1024 = (89409054786897/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25798 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38430174 1024 = (2794357876847/160000000000 : Rat) := hi_bits (certified_bits _ _ 25800 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b139 : blockOK 1024 38430174 38467703 = true := by
  have ha : logLo 38430174 1024 = (894159862587/51200000000 : Rat) := lo_bits (certified_bits _ _ 25800 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38467703 1024 = (1397233090547/80000000000 : Rat) := hi_bits (certified_bits _ _ 25801 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=609) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N609
