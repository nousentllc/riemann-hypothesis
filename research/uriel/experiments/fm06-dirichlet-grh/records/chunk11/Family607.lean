import SieveBridge
import C11Sum607
namespace FM06.C11.N607
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨607, (12917077/524288 : Rat), (25834155/1048576 : Rat), (65620243559001/10240000000000 : Rat), (256356152649/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (18674330597460175556213577285355744917853984541230510141506261943611584835452768249850484255679622402903964853760746828155458201440285625447453311229702541237132873660207266188665386985303577891206574994126248637533332765407321596925005086021408779785009430992497683347/3863715151414784552973968067075412498634043772505452862521884044670499263871628900558758488960984624441359625301579767722923428070613067100314604249424262155346359958812763010970689380759508742181573721221454856459414602497553944690869123937970940141554560000000000000 : Rat)⟩
def anchor := endpoints base 0 (2789809098473/160000000000 : Rat)
theorem core_eq : coreData 607 = base := by
  unfold coreData; simp only [show 607<NP by decide,ite_true,Sum607.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1456914100991+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,428674708611), (3,280624644046), (5,175764037890), (7,150763090912), (11,122844496126), (13,113980519660), (17,101191766446), (19,96371951500), (23,88698940566), (29,80324590635), (31,78090091855), (37,72511841357), (41,69492695471), (43,68144248926), (47,65708834120), (53,62580597841), (59,59940867038), (61,59144898971), (67,56980496984), (71,55687857913), (73,55081739386), (79,53399345517), (83,52378995477), (89,50977008633), (97,49308941457), (101,48546562025), (103,48186235236), (107,47484452876), (109,47150588615), (113,46506854338), (127,44484682637), (131,43964650916), (137,43227765391), (139,42993920236), (149,41882819339), (151,41672274518), (157,41070171037), (163,40494876208), (167,40133147724), (173,39603865748), (179,39105262228), (181,38945621021), (191,38171714530), (193,38026008687), (197,37738803230), (199,37597225351), (211,36787550200), (223,36040712463), (227,35805753493), (229,35689649818), (233,35464655435), (239,35131188587), (241,35024686320), (251,34503438872), (257,34203699177), (263,33914378353), (269,33630550251), (271,33538627979), (277,33270760916), (281,33096373265), (283,33007665448), (293,32589710057), (307,32034431859), (311,31882758762), (313,31809784554), (317,31660414721), (331,31160273641), (337,30952899115), (347,30622532699), (349,30560064213), (353,30431435160), (359,30242811378), (367,29996485681), (373,29817750235), (379,29645667676), (383,29529073173), (389,29360346131), (397,29141332294), (401,29037542582), (409,28823271298), (419,28570819962), (421,28520857233), (431,28273564829), (433,28224596599), (439,28083116105), (443,27986577614), (449,27847361032), (457,27666723331), (461,27581695911), (463,27534920774), (467,27446229577), (479,27192125134), (487,27023673517), (491,26942369081), (499,26781106142), (503,26705561767), (509,26586386682), (521,26359632903), (523,26320710676), (541,25992260538), (547,25887313440), (557,25712614334), (563,25609648532), (569,25511774305), (571,25474918075), (577,25377950597), (587,25217789119), (593,25122535954), (599,25027896374), (601,24996483592), (607,24902638915)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 36850598≤q) (hi : q<37357618) :
    sumDiv q (wList anchor) 0 ≤ 1456914100991 ∨ Ankeny.Checker.checkGen q 607=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88698940566 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1227≤k ∧ k≤1244 := by omega
  let j : Fin 18 := ⟨k-1227,by omega⟩
  have tab : ∀ i : Fin 18, let z := 30030*(i.val+1227);
      (decide (z < 36850598) || decide (37357618 ≤ z) || decide (sumDiv z ws 0 ≤ 1456914100991))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1227=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b96 : blockOK 1024 36850598 36886584 = true := by
  have ha : logLo 36850598 1024 = (89201110632807/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25738 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36886584 1024 = (139387565889/8000000000 : Rat) := hi_bits (certified_bits _ _ 25739 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b97 : blockOK 1024 36886584 36922606 = true := by
  have ha : logLo 36886584 1024 = (178409152737417/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25739 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36922606 1024 = (1393983963137/80000000000 : Rat) := hi_bits (certified_bits _ _ 25741 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b98 : blockOK 1024 36922606 36958663 = true := by
  have ha : logLo 36922606 1024 = (178423015681023/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25741 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36958663 1024 = (2788076230521/160000000000 : Rat) := hi_bits (certified_bits _ _ 25742 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b99 : blockOK 1024 36958663 36994755 = true := by
  have ha : logLo 36958663 1024 = (89214973576413/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25742 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36994755 1024 = (557658567803/32000000000 : Rat) := hi_bits (certified_bits _ _ 25744 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b100 : blockOK 1024 36994755 37030882 = true := by
  have ha : logLo 36994755 1024 = (11152738131027/640000000000 : Rat) := lo_bits (certified_bits _ _ 25744 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37030882 1024 = (1394200571631/80000000000 : Rat) := hi_bits (certified_bits _ _ 25745 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b101 : blockOK 1024 37030882 37067044 = true := by
  have ha : logLo 37030882 1024 = (35690148313647/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25745 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37067044 1024 = (697154437939/40000000000 : Rat) := hi_bits (certified_bits _ _ 25747 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b102 : blockOK 1024 37067044 37103242 = true := by
  have ha : logLo 37067044 1024 = (178464604511841/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25747 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37103242 1024 = (2788726056003/160000000000 : Rat) := hi_bits (certified_bits _ _ 25748 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b103 : blockOK 1024 37103242 37139475 = true := by
  have ha : logLo 37103242 1024 = (44617883995911/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25748 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37139475 1024 = (11155337441/640000000 : Rat) := hi_bits (certified_bits _ _ 25749 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b104 : blockOK 1024 37139475 37175744 = true := by
  have ha : logLo 37139475 1024 = (178478467455447/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25749 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37175744 1024 = (348631371093/20000000000 : Rat) := hi_bits (certified_bits _ _ 25751 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b105 : blockOK 1024 37175744 37212048 = true := by
  have ha : logLo 37175744 1024 = (178492330399053/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25751 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37212048 1024 = (2789159272991/160000000000 : Rat) := hi_bits (certified_bits _ _ 25752 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b106 : blockOK 1024 37212048 37248387 = true := by
  have ha : logLo 37212048 1024 = (22312407733857/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25752 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37248387 1024 = (557875176297/32000000000 : Rat) := hi_bits (certified_bits _ _ 25754 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b107 : blockOK 1024 37248387 37284762 = true := by
  have ha : logLo 37248387 1024 = (89256562407231/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25754 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37284762 1024 = (697371046433/40000000000 : Rat) := hi_bits (certified_bits _ _ 25755 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b108 : blockOK 1024 37284762 37321172 = true := by
  have ha : logLo 37284762 1024 = (35704011257253/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25755 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37321172 1024 = (1394850397113/80000000000 : Rat) := hi_bits (certified_bits _ _ 25757 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b109 : blockOK 1024 37321172 37357618 = true := by
  have ha : logLo 37321172 1024 = (178533919229871/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25757 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37357618 1024 = (2789809098473/160000000000 : Rat) := hi_bits (certified_bits _ _ 25758 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=607) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N607
