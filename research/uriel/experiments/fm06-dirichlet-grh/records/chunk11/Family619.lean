import SieveBridge
import C11Sum619
namespace FM06.C11.N619
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨619, (26088267/1048576 : Rat), (6522067/262144 : Rat), (8227657030161/1280000000000 : Rat), (1028565433759/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4389660769256766871462404636778196377735014363429564894924989029088700383723160700782792971483914205662610948920686684426729848450125280745947364322872772990105539364789085878991415195701484293691908706080787367745900437657667874995251547417617958644936575548154194203489888003/904568350927332510386017282128047016609791468532405845124735603755519638388009848372506966366600478131677161402695868021989797748854818463232067669035504697270841222578933542000081622025469894549550679542327824026995538979789729968738705562539907002841643580173440000000000000 : Rat)⟩
def anchor := endpoints base 0 (2817318377211/160000000000 : Rat)
theorem core_eq : coreData 619 = base := by
  unfold coreData; simp only [show 619<NP by decide,ite_true,Sum619.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1480562981613+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,431884587400), (3,282736408160), (5,177094335486), (7,151912956262), (11,123795307655), (13,114868834221), (17,101990641070), (19,97137376899), (23,89411495559), (29,80979944266), (31,78730302752), (37,73114421681), (41,70075054192), (43,68717596722), (47,66265964454), (53,63117016864), (59,60459882613), (61,59658698531), (67,57480106748), (71,56179031845), (73,55568961673), (79,53875629107), (83,52848659278), (89,51437595060), (97,49758757974), (101,48991471764), (103,48628814354), (107,47922529208), (109,47586516233), (113,46938647864), (127,44903531393), (131,44380177791), (137,43638584864), (139,43403243236), (149,42285061311), (151,42073177911), (157,41467234709), (163,40888283740), (167,40524246806), (173,39991606300), (179,39489830020), (181,39329170778), (191,38550351419), (193,38403716905), (197,38114684759), (199,37972208242), (211,37157394521), (223,36405815560), (227,36169362394), (229,36052521519), (233,35826094002), (239,35490511577), (241,35383330595), (251,34858770283), (257,34557125802), (263,34265964725), (269,33980335328), (271,33887828565), (277,33618254870), (281,33442756154), (283,33353486539), (293,32932867486), (307,32374050024), (311,32221408823), (313,32147966614), (317,31997644828), (331,31494310562), (337,31285612789), (347,30953132304), (349,30890261759), (353,30760810069), (359,30570978729), (367,30323076359), (373,30143194826), (379,29970005546), (383,29852664582), (389,29682853874), (397,29462431892), (401,29357971320), (409,29142324275), (419,28888243930), (421,28837959000), (431,28589072681), (433,28539788974), (439,28397393637), (443,28300233591), (449,28160117430), (457,27978310670), (461,27892729693), (463,27845653733), (467,27756388936), (479,27500635080), (487,27331091617), (491,27249258689), (499,27086947734), (503,27010909354), (509,26890960036), (521,26662727356), (523,26623552329), (541,26292957645), (547,26187323479), (557,26011481666), (563,25907841794), (569,25809324090), (571,25772228369), (577,25674623361), (587,25513408866), (593,25417529399), (599,25322267496), (601,25290648136), (607,25196186257), (613,25106687558), (617,25044416027), (619,25013373923)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 43714704≤q) (hi : q<44359443) :
    sumDiv q (wList anchor) 0 ≤ 1480562981613 ∨ Ankeny.Checker.checkGen q 619=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89411495559 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 43714704) || decide (44359443 ≤ z) || decide (sumDiv z ws 0 ≤ 1480562981613))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b271 : blockOK 1024 43714704 43757394 = true := by
  have ha : logLo 43714704 1024 = (18014895215997/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25990 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43757394 1024 = (2815152292271/160000000000 : Rat) := hi_bits (certified_bits _ _ 25992 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b272 : blockOK 1024 43757394 43800125 = true := by
  have ha : logLo 43757394 1024 = (22520351887947/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25992 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43800125 1024 = (1407630298259/80000000000 : Rat) := hi_bits (certified_bits _ _ 25993 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b273 : blockOK 1024 43800125 43842898 = true := by
  have ha : logLo 43800125 1024 = (180169746575379/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25993 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43842898 1024 = (703869301253/40000000000 : Rat) := hi_bits (certified_bits _ _ 25995 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b274 : blockOK 1024 43842898 43885713 = true := by
  have ha : logLo 43842898 1024 = (36036721903797/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25995 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43885713 1024 = (2815585509259/160000000000 : Rat) := hi_bits (certified_bits _ _ 25996 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b275 : blockOK 1024 43885713 43928570 = true := by
  have ha : logLo 43885713 1024 = (45047635247697/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25996 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43928570 1024 = (1407846906753/80000000000 : Rat) := hi_bits (certified_bits _ _ 25997 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b276 : blockOK 1024 43928570 43971468 = true := by
  have ha : logLo 43928570 1024 = (180197472462591/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25997 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43971468 1024 = (1407955211/80000000 : Rat) := hi_bits (certified_bits _ _ 25999 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b277 : blockOK 1024 43971468 44014408 = true := by
  have ha : logLo 43971468 1024 = (180211335406197/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25999 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44014408 1024 = (2816018726247/160000000000 : Rat) := hi_bits (certified_bits _ _ 26000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b278 : blockOK 1024 44014408 44057390 = true := by
  have ha : logLo 44014408 1024 = (90109133439/5120000000 : Rat) := lo_bits (certified_bits _ _ 26000 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44057390 1024 = (2816235334741/160000000000 : Rat) := hi_bits (certified_bits _ _ 26002 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b279 : blockOK 1024 44057390 44100414 = true := by
  have ha : logLo 44057390 1024 = (90116064910803/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26002 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44100414 1024 = (704085909747/40000000000 : Rat) := hi_bits (certified_bits _ _ 26003 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b280 : blockOK 1024 44100414 44143480 = true := by
  have ha : logLo 44100414 1024 = (180239061293409/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26003 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44143480 1024 = (1408280123741/80000000000 : Rat) := hi_bits (certified_bits _ _ 26005 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b281 : blockOK 1024 44143480 44186588 = true := by
  have ha : logLo 44143480 1024 = (36050584847403/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26005 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44186588 1024 = (2816668551729/160000000000 : Rat) := hi_bits (certified_bits _ _ 26006 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b282 : blockOK 1024 44186588 44229738 = true := by
  have ha : logLo 44186588 1024 = (90129927854409/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26006 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44229738 1024 = (2816885160223/160000000000 : Rat) := hi_bits (certified_bits _ _ 26008 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b283 : blockOK 1024 44229738 44272931 = true := by
  have ha : logLo 44229738 1024 = (22534214831553/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26008 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44272931 1024 = (281699346447/16000000000 : Rat) := hi_bits (certified_bits _ _ 26009 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b284 : blockOK 1024 44272931 44316166 = true := by
  have ha : logLo 44272931 1024 = (180280650124227/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26009 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44316166 1024 = (2817101768717/160000000000 : Rat) := hi_bits (certified_bits _ _ 26010 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b285 : blockOK 1024 44316166 44359443 = true := by
  have ha : logLo 44316166 1024 = (18028758159603/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26010 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44359443 1024 = (2817318377211/160000000000 : Rat) := hi_bits (certified_bits _ _ 26012 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=619) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N619
