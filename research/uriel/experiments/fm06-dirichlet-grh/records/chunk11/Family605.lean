import SieveBridge
import C11Sum605
namespace FM06.C11.N605
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨605, (25791559/1048576 : Rat), (3223945/131072 : Rat), (32792793099993/5120000000000 : Rat), (1024883089361/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (15372075496045053441098411462507915322391773686598117889590419082588070138872796519047271584634383815023599027570426180687698606198457510954825350378225632007183279415757270439505330749093832677508970900855549131291664379934117243787413569016511294546636055824645273/3182631920440514458792395442401492997227383667632168750018026395939455736302824465040163499967862128864381898930461093676213696928017353459896708607433494361899802272498157340173549737034191715141329259655234642882549095961741305346679673754506540479040000000000000 : Rat)⟩
def anchor := endpoints base 0 (2785260320099/160000000000 : Rat)
theorem core_eq : coreData 605 = base := by
  unfold coreData; simp only [show 605<NP by decide,ite_true,Sum605.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1452918282327+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,428131854513), (3,280266285262), (5,175538803036), (7,150568196916), (11,122683090110), (13,113829632784), (17,101055939208), (19,96241758442), (23,88577656123), (29,80212949290), (31,77981004413), (37,72409102487), (41,69393369691), (43,68046444349), (47,65613767997), (53,62489030406), (59,59852240617), (61,59057154355), (67,56895151517), (71,55603939260), (73,54998489198), (79,53317946195), (83,52298716537), (89,50898266396), (97,49232023084), (101,48470474887), (103,48110542852), (107,47409523545), (109,47076023384), (113,46432989768), (127,44413012923), (131,43893544656), (137,43157457703), (139,42923866415), (149,41813967248), (151,41603649669), (157,41002197982), (163,40427524012), (167,40066187485), (173,39537476037), (179,39039411476), (181,38879943198), (191,38106871602), (193,37961323561), (197,37674428566), (199,37533003450), (211,36724201987), (223,35978170607), (227,35743465781), (229,35627487518), (233,35402736901), (239,35069630043), (241,34963243242), (251,34442559581), (257,34143144111), (263,33854136552), (269,33570615179), (271,33478792430), (277,33211215947), (281,33037017494), (283,32948405394), (293,32530903671), (307,31976228435), (311,31824720286), (313,31751825791), (317,31602618194), (331,31103021349), (337,30895872414), (347,30565866394), (349,30503466426), (353,30374977648), (359,30186559781), (367,29940502991), (373,29761963014), (379,29590069188), (383,29473602047), (389,29305059868), (397,29086286264), (401,28982610963), (409,28768574479), (419,28516401094), (421,28466493352), (431,28219473010), (433,28170558638), (439,28029234286), (443,27932801933), (449,27793738931), (457,27613300819), (461,27528367865), (463,27481644126), (467,27393050890), (479,27139228085), (487,26970962968), (491,26889748792), (499,26728664868), (503,26653204834), (509,26534162033), (521,26307660886), (523,26268781869), (541,25940698163), (547,25835868461), (557,25661364652), (563,25558514065), (569,25460749787), (571,25423934533), (577,25327076006), (587,25167094513), (593,25071948416), (599,24977415235), (601,24946037774)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 35787179≤q) (hi : q<36314997) :
    sumDiv q (wList anchor) 0 ≤ 1452918282327 ∨ Ankeny.Checker.checkGen q 605=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88577656123 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1191≤k ∧ k≤1209 := by omega
  let j : Fin 19 := ⟨k-1191,by omega⟩
  have tab : ∀ i : Fin 19, let z := 30030*(i.val+1191);
      (decide (z < 35787179) || decide (36314997 ≤ z) || decide (sumDiv z ws 0 ≤ 1452918282327))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1191=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b66 : blockOK 1024 35787179 35822127 = true := by
  have ha : logLo 35787179 1024 = (35620833595617/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25695 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35822127 1024 = (2783094235159/160000000000 : Rat) := hi_bits (certified_bits _ _ 25696 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b67 : blockOK 1024 35822127 35857109 = true := by
  have ha : logLo 35822127 1024 = (5565971857809/320000000000 : Rat) := lo_bits (certified_bits _ _ 25696 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35857109 1024 = (2783310843653/160000000000 : Rat) := hi_bits (certified_bits _ _ 25698 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b68 : blockOK 1024 35857109 35892125 = true := by
  have ha : logLo 35857109 1024 = (89062481196747/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25698 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35892125 1024 = (27834191479/1600000000 : Rat) := hi_bits (certified_bits _ _ 25699 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b69 : blockOK 1024 35892125 35927175 = true := by
  have ha : logLo 35892125 1024 = (178131893865297/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25699 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35927175 1024 = (2783527452147/160000000000 : Rat) := hi_bits (certified_bits _ _ 25700 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b70 : blockOK 1024 35927175 35962260 = true := by
  have ha : logLo 35927175 1024 = (1781388253371/102400000000 : Rat) := lo_bits (certified_bits _ _ 25700 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35962260 1024 = (2783744060641/160000000000 : Rat) := hi_bits (certified_bits _ _ 25702 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b71 : blockOK 1024 35962260 35997379 = true := by
  have ha : logLo 35962260 1024 = (89076344140353/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25702 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35997379 1024 = (347981545611/20000000000 : Rat) := hi_bits (certified_bits _ _ 25703 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b72 : blockOK 1024 35997379 36032532 = true := by
  have ha : logLo 35997379 1024 = (178159619752509/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25703 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36032532 1024 = (1392034486691/80000000000 : Rat) := hi_bits (certified_bits _ _ 25705 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b73 : blockOK 1024 36032532 36067720 = true := by
  have ha : logLo 36032532 1024 = (35634696539223/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25705 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36067720 1024 = (2784177277629/160000000000 : Rat) := hi_bits (certified_bits _ _ 25706 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b74 : blockOK 1024 36067720 36102942 = true := by
  have ha : logLo 36067720 1024 = (89090207083959/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25706 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36102942 1024 = (2784393886123/160000000000 : Rat) := hi_bits (certified_bits _ _ 25708 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b75 : blockOK 1024 36102942 36138198 = true := by
  have ha : logLo 36102942 1024 = (44548569277881/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25708 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36138198 1024 = (278450219037/16000000000 : Rat) := hi_bits (certified_bits _ _ 25709 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b76 : blockOK 1024 36138198 36173489 = true := by
  have ha : logLo 36138198 1024 = (178201208583327/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25709 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36173489 1024 = (174044924929/10000000000 : Rat) := hi_bits (certified_bits _ _ 25711 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b77 : blockOK 1024 36173489 36208814 = true := by
  have ha : logLo 36173489 1024 = (178215071526933/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25711 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36208814 1024 = (2784827103111/160000000000 : Rat) := hi_bits (certified_bits _ _ 25712 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b78 : blockOK 1024 36208814 36244174 = true := by
  have ha : logLo 36208814 1024 = (11138875187421/640000000000 : Rat) := lo_bits (certified_bits _ _ 25712 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36244174 1024 = (1392467703679/80000000000 : Rat) := hi_bits (certified_bits _ _ 25713 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b79 : blockOK 1024 36244174 36279568 = true := by
  have ha : logLo 36244174 1024 = (178228934470539/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25713 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36279568 1024 = (696288003963/40000000000 : Rat) := hi_bits (certified_bits _ _ 25715 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b80 : blockOK 1024 36279568 36314997 = true := by
  have ha : logLo 36279568 1024 = (35648559482829/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25715 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 36314997 1024 = (2785260320099/160000000000 : Rat) := hi_bits (certified_bits _ _ 25716 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=605) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N605
