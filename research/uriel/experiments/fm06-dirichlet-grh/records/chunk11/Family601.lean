import SieveBridge
import C11Sum601
namespace FM06.C11.N601
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨601, (6426539/262144 : Rat), (25706157/1048576 : Rat), (16379067870489/2560000000000 : Rat), (1023800046891/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3837764737047253094584043061188070462681815598978816068261376327489917831364957334534240295520708910717082937304316426702460386360197486246071006533601073567348077570462637129383023429410036779730535437157476304393110683932238436168531839327603668809124380336619587/795657980110128614698098860600373249306845916908042187504506598984863934075706116260040874991965532216095474732615273419053424232004338364974177151858373590474950568124539335043387434258547928785332314913808660720637273990435326336669918438626635119760000000000000 : Rat)⟩
def anchor := endpoints base 0 (86751701847/5000000000 : Rat)
theorem core_eq : coreData 601 = base := by
  unfold coreData; simp only [show 601<NP by decide,ite_true,Sum601.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1444989308237+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,427044736626), (3,279548967625), (5,175087819942), (7,150178023768), (11,122360031752), (13,113527655476), (17,100784141445), (19,95981251229), (23,88335000689), (29,79989616648), (31,77762789076), (37,72203607574), (41,69194713211), (43,67850835684), (47,65423645865), (53,62305917708), (59,59675019894), (61,58881700164), (67,56724503529), (71,55436149517), (73,54832038531), (79,53155203123), (83,52138217727), (89,50740845726), (97,49078255653), (101,48318372390), (103,47959231046), (107,47259740063), (109,46926969165), (113,46285338892), (127,44269757935), (131,43751418126), (137,43016930497), (139,42783847634), (149,41676355121), (151,41466492618), (157,40866346227), (163,40292915564), (167,39932363961), (173,39404794990), (179,38907809697), (181,38748687710), (191,37977287930), (193,37832055880), (197,37545782557), (199,37404663331), (211,36597611294), (223,35853194480), (227,35618998522), (229,35503271364), (233,35279008835), (239,34946622753), (241,34840467143), (251,34320912291), (257,34022145970), (263,33733765612), (269,33450858336), (271,33359234844), (277,33092240133), (281,32918420471), (283,32829999996), (293,32413406542), (307,31859938442), (311,31708760514), (313,31636025610), (317,31487142802), (331,30988635478), (337,30781938153), (347,30452653609), (349,30390390811), (353,30262182841), (359,30074177189), (367,29828658701), (373,29650510019), (379,29478994007), (383,29362781811), (389,29194609690), (397,28976316977), (401,28872870709), (409,28659304223), (419,28407687228), (421,28357889552), (431,28111413796), (433,28062607228), (439,27921595425), (443,27825375520), (449,27686619932), (457,27506581326), (461,27421837466), (463,27375216602), (467,27286819443), (479,27033560374), (487,26865668551), (491,26784635037), (499,26623909422), (503,26548618208), (509,26429840178), (521,26203844688), (523,26165052152), (541,25837701866), (547,25733107131), (557,25558994206), (563,25456374214), (569,25358830001), (571,25322096752), (577,25225456289), (587,25065835028), (593,24970903217), (599,24876582985), (601,24845276217)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 33784480≤q) (hi : q<34282759) :
    sumDiv q (wList anchor) 0 ≤ 1444989308237 ∨ Ankeny.Checker.checkGen q 601=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88335000689 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1125≤k ∧ k≤1141 := by omega
  let j : Fin 17 := ⟨k-1125,by omega⟩
  have tab : ∀ i : Fin 17, let z := 30030*(i.val+1125);
      (decide (z < 33784480) || decide (34282759 ≤ z) || decide (sumDiv z ws 0 ≤ 1444989308237))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1125=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b7 : blockOK 1024 33784480 33817472 = true := by
  have ha : logLo 33784480 1024 = (17751499287483/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25610 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33817472 1024 = (693472093541/40000000000 : Rat) := hi_bits (certified_bits _ _ 25611 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b8 : blockOK 1024 33817472 33850496 = true := by
  have ha : logLo 33817472 1024 = (177521924346633/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25611 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33850496 1024 = (2773996678411/160000000000 : Rat) := hi_bits (certified_bits _ _ 25612 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b9 : blockOK 1024 33850496 33883553 = true := by
  have ha : logLo 33850496 1024 = (44382213954609/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25612 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33883553 1024 = (554842657381/32000000000 : Rat) := hi_bits (certified_bits _ _ 25614 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b10 : blockOK 1024 33883553 33916642 = true := by
  have ha : logLo 33883553 1024 = (88771359381021/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25614 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33916642 1024 = (173395099447/10000000000 : Rat) := hi_bits (certified_bits _ _ 25615 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b11 : blockOK 1024 33916642 33949763 = true := by
  have ha : logLo 33916642 1024 = (35509930046769/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25615 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33949763 1024 = (1387269099823/80000000000 : Rat) := hi_bits (certified_bits _ _ 25617 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b12 : blockOK 1024 33949763 33982917 = true := by
  have ha : logLo 33949763 1024 = (177563513177451/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25617 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33982917 1024 = (2774646503893/160000000000 : Rat) := hi_bits (certified_bits _ _ 25618 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b13 : blockOK 1024 33982917 34016103 = true := by
  have ha : logLo 33982917 1024 = (88785222324627/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25618 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34016103 1024 = (2774863112387/160000000000 : Rat) := hi_bits (certified_bits _ _ 25620 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b14 : blockOK 1024 34016103 34049321 = true := by
  have ha : logLo 34016103 1024 = (8879215379643/512000000000 : Rat) := lo_bits (certified_bits _ _ 25620 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34049321 1024 = (1387485708317/80000000000 : Rat) := hi_bits (certified_bits _ _ 25621 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b15 : blockOK 1024 34049321 34082572 = true := by
  have ha : logLo 34049321 1024 = (177591239064663/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25621 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34082572 1024 = (346898503141/20000000000 : Rat) := hi_bits (certified_bits _ _ 25623 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b16 : blockOK 1024 34082572 34115855 = true := by
  have ha : logLo 34082572 1024 = (177605102008269/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25623 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34115855 1024 = (4440474127/256000000 : Rat) := hi_bits (certified_bits _ _ 25624 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b17 : blockOK 1024 34115855 34149171 = true := by
  have ha : logLo 34115855 1024 = (22201504185009/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25624 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34149171 1024 = (1387702316811/80000000000 : Rat) := hi_bits (certified_bits _ _ 25625 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b18 : blockOK 1024 34149171 34182519 = true := by
  have ha : logLo 34149171 1024 = (284190343923/16384000000 : Rat) := lo_bits (certified_bits _ _ 25625 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34182519 1024 = (693905310529/40000000000 : Rat) := hi_bits (certified_bits _ _ 25627 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b19 : blockOK 1024 34182519 34215900 = true := by
  have ha : logLo 34182519 1024 = (177632827895481/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25627 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34215900 1024 = (2775729546363/160000000000 : Rat) := hi_bits (certified_bits _ _ 25628 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b20 : blockOK 1024 34215900 34249313 = true := by
  have ha : logLo 34215900 1024 = (44409939841821/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25628 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34249313 1024 = (2775946154857/160000000000 : Rat) := hi_bits (certified_bits _ _ 25630 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b21 : blockOK 1024 34249313 34282759 = true := by
  have ha : logLo 34249313 1024 = (17765362231089/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25630 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34282759 1024 = (86751701847/5000000000 : Rat) := hi_bits (certified_bits _ _ 25631 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=601) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N601
