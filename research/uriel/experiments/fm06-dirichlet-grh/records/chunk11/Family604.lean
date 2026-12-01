import SieveBridge
import C11Sum604
namespace FM06.C11.N604
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨604, (25770235/1048576 : Rat), (6442559/262144 : Rat), (3278586162819/512000000000 : Rat), (1024666480867/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (245869559292605088973335472341377402002835456563712965547728207458166289858645583538351732427438349971070858386224504687025746616292153240520282851942096046019486295490010764945291149893424071047357545536287382179174893601016715218697391851049849135227016236099103693/50922110727048231340678327078423887955638138682114700000288422335031291780845191440642615999485794061830110382887377498819419150848277655358347337718935909790396836359970517442776795792547067442261268154483754286120785535387860885546874780072104647664640000000000000 : Rat)⟩
def anchor := endpoints base 0 (86968310341/5000000000 : Rat)
theorem core_eq : coreData 604 = base := by
  unfold coreData; simp only [show 604<NP by decide,ite_true,Sum604.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1450895060410+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,427879004366), (3,280104124228), (5,175434897093), (7,150479109524), (11,122610301827), (13,113761946744), (17,100995537700), (19,96184074760), (23,88524258588), (29,80164174410), (31,77933449822), (37,72364574283), (41,69350462993), (43,68004259284), (47,65572879650), (53,62449793736), (59,59814388393), (61,59019715987), (67,56858838209), (71,55568293186), (73,54963155389), (79,53283475349), (83,52264767037), (89,50865030609), (97,49199632132), (101,48438467971), (103,48078718549), (107,47378050867), (109,47044718583), (113,46402007528), (127,44383037827), (131,43863827358), (137,43128105397), (139,42894630131), (149,41785278479), (151,41575064186), (157,40973908924), (163,40399516504), (167,40038357890), (173,39509904437), (179,39012083630), (181,38852693583), (191,38079998376), (193,37934521533), (197,37647766383), (199,37506409965), (211,36698000829), (223,35952330733), (227,35717739702), (229,35601817512), (233,35377176014), (239,35044229790), (241,34937894601), (251,34417462281), (257,34118191118), (263,33829322903), (269,33545937629), (271,33454159056), (277,33186711607), (281,33012597091), (283,32924027278), (293,32506726518), (307,31952317802), (311,31800882503), (313,31728023301), (317,31578887210), (331,31079530111), (337,30872480332), (347,30542632782), (349,30480263025), (353,30351835801), (359,30163508274), (367,29917569292), (373,29739114944), (379,29567303879), (383,29450892359), (389,29282431021), (397,29063762417), (401,28960137259), (409,28746203078), (419,28494151044), (421,28444267271), (431,28197365357), (433,28148474395), (439,28007218052), (443,27910831737), (449,27771835473), (457,27591484088), (461,27506592326), (463,27459890777), (467,27371339995), (479,27117639423), (487,26949455012), (491,26868279942), (499,26707273483), (503,26631850091), (509,26512864409), (521,26286472522), (523,26247612105), (541,25919686553), (547,25814907527), (557,25640487844), (563,25537686851), (569,25439970029), (571,25403172267), (577,25306360701), (587,25146456681), (593,25051356609), (599,24956869123), (601,24925506822)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 35301472≤q) (hi : q<35787179) :
    sumDiv q (wList anchor) 0 ≤ 1450895060410 ∨ Ankeny.Checker.checkGen q 604=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88524258588 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1175≤k ∧ k≤1191 := by omega
  let j : Fin 17 := ⟨k-1175,by omega⟩
  have tab : ∀ i : Fin 17, let z := 30030*(i.val+1175);
      (decide (z < 35301472) || decide (35787179 ≤ z) || decide (sumDiv z ws 0 ≤ 1450895060410))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1175=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b52 : blockOK 1024 35301472 35335946 = true := by
  have ha : logLo 35301472 1024 = (88979303535111/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25674 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35335946 1024 = (2780928150219/160000000000 : Rat) := hi_bits (certified_bits _ _ 25676 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b53 : blockOK 1024 35335946 35370453 = true := by
  have ha : logLo 35335946 1024 = (44493117503457/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25676 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35370453 1024 = (1390518227233/80000000000 : Rat) := hi_bits (certified_bits _ _ 25677 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b54 : blockOK 1024 35370453 35404994 = true := by
  have ha : logLo 35370453 1024 = (177979401485631/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25677 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35404994 1024 = (34765663287/2000000000 : Rat) := hi_bits (certified_bits _ _ 25679 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b55 : blockOK 1024 35404994 35439569 = true := by
  have ha : logLo 35404994 1024 = (177993264429237/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25679 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35439569 1024 = (2781361367207/160000000000 : Rat) := hi_bits (certified_bits _ _ 25680 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b56 : blockOK 1024 35439569 35474177 = true := by
  have ha : logLo 35439569 1024 = (2225002448763/128000000000 : Rat) := lo_bits (certified_bits _ _ 25680 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35474177 1024 = (2781577975701/160000000000 : Rat) := hi_bits (certified_bits _ _ 25682 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b57 : blockOK 1024 35474177 35508819 = true := by
  have ha : logLo 35474177 1024 = (89007029422323/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25682 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35508819 1024 = (695421569987/40000000000 : Rat) := hi_bits (certified_bits _ _ 25683 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b58 : blockOK 1024 35508819 35543495 = true := by
  have ha : logLo 35508819 1024 = (178020990316449/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25683 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35543495 1024 = (1390951444221/80000000000 : Rat) := hi_bits (certified_bits _ _ 25685 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b59 : blockOK 1024 35543495 35578205 = true := by
  have ha : logLo 35543495 1024 = (35606970652011/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25685 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35578205 1024 = (2782011192689/160000000000 : Rat) := hi_bits (certified_bits _ _ 25686 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b60 : blockOK 1024 35578205 35612949 = true := by
  have ha : logLo 35578205 1024 = (89020892365929/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25686 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35612949 1024 = (347764937117/20000000000 : Rat) := hi_bits (certified_bits _ _ 25687 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b61 : blockOK 1024 35612949 35647727 = true := by
  have ha : logLo 35612949 1024 = (178048716203661/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25687 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35647727 1024 = (278233610543/16000000000 : Rat) := hi_bits (certified_bits _ _ 25689 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b62 : blockOK 1024 35647727 35682539 = true := by
  have ha : logLo 35647727 1024 = (178062579147267/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25689 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35682539 1024 = (2782444409677/160000000000 : Rat) := hi_bits (certified_bits _ _ 25690 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b63 : blockOK 1024 35682539 35717385 = true := by
  have ha : logLo 35682539 1024 = (17806951061907/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25690 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35717385 1024 = (2782661018171/160000000000 : Rat) := hi_bits (certified_bits _ _ 25692 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b64 : blockOK 1024 35717385 35752265 = true := by
  have ha : logLo 35717385 1024 = (44520843390669/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25692 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35752265 1024 = (1391384661209/80000000000 : Rat) := hi_bits (certified_bits _ _ 25693 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b65 : blockOK 1024 35752265 35787179 = true := by
  have ha : logLo 35752265 1024 = (178090305034479/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25693 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35787179 1024 = (86968310341/5000000000 : Rat) := hi_bits (certified_bits _ _ 25695 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=604) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N604
