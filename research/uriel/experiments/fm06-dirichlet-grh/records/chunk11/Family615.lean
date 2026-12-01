import SieveBridge
import C11Sum615
namespace FM06.C11.N615
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨615, (26003839/1048576 : Rat), (203155/8192 : Rat), (32875970761629/5120000000000 : Rat), (1027482391289/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5739119018238805382941410602162152126463383629842362902387109194939465212076236099565818124343165605497943603091990280642580267793514145739343280073625815012202795316264886073669994733190379594385603793410595457297004212430402222360065696343274970740188713465918987741793/1184228693908631465486521212558613930831334416272921302362957459691508024376654258021259476866541787391276725154934198807076030703642905066246426202448536350613659327376111862862516295202789429478652345554375913504810575665500284047751386486988093153386472640000000000000 : Rat)⟩
def anchor := endpoints base 0 (351014064527/20000000000 : Rat)
theorem core_eq : coreData 615 = base := by
  unfold coreData; simp only [show 615<NP by decide,ite_true,Sum615.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1472761517351+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,430803938088), (3,282021851901), (5,176645709935), (7,151524553487), (11,123473383964), (13,114567795745), (17,101719506159), (19,96877430930), (23,89169243161), (29,80756847100), (31,78512279387), (37,72909012138), (41,69876426981), (43,68521992555), (47,66075802746), (53,62933809380), (59,60282521561), (61,59483090628), (67,57309268841), (71,56011031055), (73,55402290134), (79,53712638321), (83,52687896730), (89,51279888974), (97,49604679888), (101,48839047330), (103,48477175200), (107,47772408219), (109,47437119640), (113,46790645355), (127,44759896488), (131,44237664248), (137,43497660670), (139,43262824299), (149,42147034399), (151,41935603362), (157,41330957640), (163,40753242708), (167,40389986073), (173,39858481524), (179,39357778344), (181,39197463410), (191,38420306579), (193,38273986288), (197,37985572386), (199,37843400097), (211,37030326420), (223,36280353544), (227,36044406589), (229,35927815527), (233,35701873555), (239,35367008263), (241,35260057285), (251,34736620128), (257,34435621596), (263,34145084647), (269,33860066412), (271,33767757950), (277,33498763225), (281,33323641493), (283,33234562626), (293,32814847574), (307,32257231702), (311,32104919218), (313,32031635855), (317,31881637410), (331,31379387838), (337,31171139722), (347,30839377581), (349,30776643591), (353,30647471518), (359,30458050646), (367,30210684336), (373,30031192470), (379,29858379412), (383,29741292369), (389,29571850210), (397,29351907169), (401,29247674671), (409,29032495790), (419,28778969607), (421,28728794312), (431,28480450476), (433,28431274165), (439,28289190161), (443,28192241779), (449,28052431871), (457,27871023108), (461,27785630479), (463,27738657038), (467,27649587602), (479,27394395385), (487,27225223878), (491,27143570955), (499,26981617027), (503,26905746832), (509,26786061363), (521,26558332544), (523,26519243710), (541,26189379909), (547,26083979897), (557,25908527654), (563,25805117609), (569,25706819208), (571,25669805251), (577,25572417566), (587,25411562104), (593,25315896224), (599,25220846583), (601,25189297691), (607,25095046369), (613,25005747937)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 41308664≤q) (hi : q<41877022) :
    sumDiv q (wList anchor) 0 ≤ 1472761517351 ∨ Ankeny.Checker.checkGen q 615=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89169243161 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 41308664) || decide (41877022 ≤ z) || decide (sumDiv z ws 0 ≤ 1472761517351))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b213 : blockOK 1024 41308664 41349004 = true := by
  have ha : logLo 41308664 1024 = (179573640000321/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25907 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41349004 1024 = (2806054735523/160000000000 : Rat) := hi_bits (certified_bits _ _ 25908 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b214 : blockOK 1024 41349004 41389383 = true := by
  have ha : logLo 41349004 1024 = (44895142868031/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25908 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41389383 1024 = (2806271344017/160000000000 : Rat) := hi_bits (certified_bits _ _ 25910 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b215 : blockOK 1024 41389383 41429802 = true := by
  have ha : logLo 41389383 1024 = (17959443441573/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25910 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41429802 1024 = (350797456033/20000000000 : Rat) := hi_bits (certified_bits _ _ 25911 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b216 : blockOK 1024 41429802 41470260 = true := by
  have ha : logLo 41429802 1024 = (179601365887533/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25911 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41470260 1024 = (2806487952511/160000000000 : Rat) := hi_bits (certified_bits _ _ 25912 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b217 : blockOK 1024 41470260 41510758 = true := by
  have ha : logLo 41470260 1024 = (22451037169917/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25912 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41510758 1024 = (561340912201/32000000000 : Rat) := hi_bits (certified_bits _ _ 25914 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b218 : blockOK 1024 41510758 41551295 = true := by
  have ha : logLo 41510758 1024 = (89811080151471/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25914 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41551295 1024 = (701703216313/40000000000 : Rat) := hi_bits (certified_bits _ _ 25915 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b219 : blockOK 1024 41551295 41591872 = true := by
  have ha : logLo 41551295 1024 = (35925818354949/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25915 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41591872 1024 = (1403514736873/80000000000 : Rat) := hi_bits (certified_bits _ _ 25917 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b220 : blockOK 1024 41591872 41632489 = true := by
  have ha : logLo 41591872 1024 = (179642954718351/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25917 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41632489 1024 = (2807137777993/160000000000 : Rat) := hi_bits (certified_bits _ _ 25918 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b221 : blockOK 1024 41632489 41673145 = true := by
  have ha : logLo 41632489 1024 = (89824943095077/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25918 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41673145 1024 = (2807354386487/160000000000 : Rat) := hi_bits (certified_bits _ _ 25920 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b222 : blockOK 1024 41673145 41713841 = true := by
  have ha : logLo 41673145 1024 = (561449216043/32000000000 : Rat) := lo_bits (certified_bits _ _ 25920 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41713841 1024 = (1403731345367/80000000000 : Rat) := hi_bits (certified_bits _ _ 25921 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b223 : blockOK 1024 41713841 41754577 = true := by
  have ha : logLo 41713841 1024 = (179670680605563/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25921 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41754577 1024 = (701919824807/40000000000 : Rat) := hi_bits (certified_bits _ _ 25923 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b224 : blockOK 1024 41754577 41795352 = true := by
  have ha : logLo 41754577 1024 = (179684543549169/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25923 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41795352 1024 = (112311504139/6400000000 : Rat) := hi_bits (certified_bits _ _ 25924 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b225 : blockOK 1024 41795352 41836167 = true := by
  have ha : logLo 41795352 1024 = (44922868755243/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25924 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41836167 1024 = (1403947953861/80000000000 : Rat) := hi_bits (certified_bits _ _ 25925 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b226 : blockOK 1024 41836167 41877022 = true := by
  have ha : logLo 41836167 1024 = (7187936259711/409600000000 : Rat) := lo_bits (certified_bits _ _ 25925 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41877022 1024 = (351014064527/20000000000 : Rat) := hi_bits (certified_bits _ _ 25927 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=615) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N615
