import SieveBridge
import C11Sum602
namespace FM06.C11.N602
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨602, (25727533/1048576 : Rat), (12863767/524288 : Rat), (13107413179473/2048000000000 : Rat), (64007809977/10000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (122850714148478560299018795654836056302020854419359079094695181457883952936286093656759270166110149077012888888766903351143528116876448720712071216276270597780930961743221553465153123176435063207008468331552579175131465788636028352620720380351053131734617424457178909/25461055363524115670339163539211943977819069341057350000144211167515645890422595720321307999742897030915055191443688749409709575424138827679173668859467954895198418179985258721388397896273533721130634077241877143060392767693930442773437390036052323832320000000000000 : Rat)⟩
def anchor := endpoints base 0 (1389218576269/80000000000 : Rat)
theorem core_eq : coreData 602 = base := by
  unfold coreData; simp only [show 602<NP by decide,ite_true,Sum602.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1446880687811+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,427335431631), (3,279745453481), (5,175209399099), (7,150284016800), (11,122448766818), (13,113610952359), (17,100859633226), (19,96053815613), (23,88402925411), (29,80052502712), (31,77824336800), (37,72261821526), (41,69251129481), (43,67906449692), (47,65477813347), (53,62358232177), (59,59725772845), (61,58931983712), (67,56773509053), (71,55484393164), (73,54879924910), (79,53202098681), (83,52184512508), (89,50786315161), (97,49122743316), (101,48362411627), (103,48003057553), (107,47303154039), (109,46970186388), (113,46328177011), (127,44311405267), (131,43792759031), (137,43057836737), (139,42824615685), (149,41716467368), (151,41506480613), (157,40905978003), (163,40332207240), (167,39971441091), (173,39443558881), (179,38946277710), (181,38787060809), (191,38015201515), (193,37869882669), (197,37583438356), (199,37442234884), (211,36634700465), (223,35889837657), (227,35655501062), (229,35539704425), (233,35315306972), (239,34982721137), (241,34876501545), (251,34356633632), (257,34057687046), (263,33769132432), (269,33486054209), (271,33394375265), (277,33127218703), (281,32953293584), (283,32864819583), (293,32447972959), (307,31894167814), (311,31742897627), (313,31670118220), (317,31521144525), (331,31022332189), (337,30815508216), (347,30486021405), (349,30423720234), (353,30295433415), (359,30107311996), (367,29861642166), (373,29683383467), (379,29511761308), (383,29395477262), (389,29227200953), (397,29008772796), (401,28905262155), (409,28691562975), (419,28439789136), (421,28389960396), (431,28143330776), (433,28094493717), (439,27953393649), (443,27857113558), (449,27718271002), (457,27538119371), (461,27453322156), (463,27406672046), (467,27318219302), (479,27064800599), (487,26896802835), (491,26815718096), (499,26654890793), (503,26579551811), (509,26460698515), (521,26234559457), (523,26195742281), (541,25868183440), (547,25763521898), (557,25589297658), (563,25486611963), (569,25389005174), (571,25352248415), (577,25255545880), (587,25095821977), (593,25000829049), (599,24906448038), (601,24875121083)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 34282759≤q) (hi : q<34788386) :
    sumDiv q (wList anchor) 0 ≤ 1446880687811 ∨ Ankeny.Checker.checkGen q 602=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88402925411 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1141≤k ∧ k≤1158 := by omega
  let j : Fin 18 := ⟨k-1141,by omega⟩
  have tab : ∀ i : Fin 18, let z := 30030*(i.val+1141);
      (decide (z < 34282759) || decide (34788386 ≤ z) || decide (sumDiv z ws 0 ≤ 1446880687811))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1141=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b22 : blockOK 1024 34282759 34316238 = true := by
  have ha : logLo 34282759 1024 = (177660553782693/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25631 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34316238 1024 = (1388135533799/80000000000 : Rat) := hi_bits (certified_bits _ _ 25633 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b23 : blockOK 1024 34316238 34349749 = true := by
  have ha : logLo 34316238 1024 = (177674416726299/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25633 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34349749 1024 = (555275874369/32000000000 : Rat) := hi_bits (certified_bits _ _ 25634 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b24 : blockOK 1024 34349749 34383293 = true := by
  have ha : logLo 34349749 1024 = (88840674099051/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25634 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34383293 1024 = (2776595980339/160000000000 : Rat) := hi_bits (certified_bits _ _ 25636 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b25 : blockOK 1024 34383293 34416870 = true := by
  have ha : logLo 34383293 1024 = (44423802785427/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25636 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34416870 1024 = (1388352142293/80000000000 : Rat) := hi_bits (certified_bits _ _ 25637 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b26 : blockOK 1024 34416870 34450480 = true := by
  have ha : logLo 34416870 1024 = (177702142613511/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25637 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34450480 1024 = (2776812588833/160000000000 : Rat) := hi_bits (certified_bits _ _ 25638 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b27 : blockOK 1024 34450480 34484123 = true := by
  have ha : logLo 34450480 1024 = (88854537042657/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25638 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34484123 1024 = (2777029197327/160000000000 : Rat) := hi_bits (certified_bits _ _ 25640 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b28 : blockOK 1024 34484123 34517798 = true := by
  have ha : logLo 34484123 1024 = (4443073425723/256000000000 : Rat) := lo_bits (certified_bits _ _ 25640 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34517798 1024 = (1388568750787/80000000000 : Rat) := hi_bits (certified_bits _ _ 25641 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b29 : blockOK 1024 34517798 34551506 = true := by
  have ha : logLo 34517798 1024 = (177729868500723/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25641 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34551506 1024 = (694338527517/40000000000 : Rat) := hi_bits (certified_bits _ _ 25643 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b30 : blockOK 1024 34551506 34585247 = true := by
  have ha : logLo 34551506 1024 = (177743731444329/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25643 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34585247 1024 = (555492482863/32000000000 : Rat) := hi_bits (certified_bits _ _ 25644 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b31 : blockOK 1024 34585247 34619021 = true := by
  have ha : logLo 34585247 1024 = (44437665729033/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25644 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34619021 1024 = (2777679022809/160000000000 : Rat) := hi_bits (certified_bits _ _ 25646 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b32 : blockOK 1024 34619021 34652828 = true := by
  have ha : logLo 34619021 1024 = (88882262929869/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25646 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34652828 1024 = (173611707941/10000000000 : Rat) := hi_bits (certified_bits _ _ 25647 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b33 : blockOK 1024 34652828 34686668 = true := by
  have ha : logLo 34652828 1024 = (177771457331541/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25647 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34686668 1024 = (55560078711/3200000000 : Rat) := hi_bits (certified_bits _ _ 25649 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b34 : blockOK 1024 34686668 34720541 = true := by
  have ha : logLo 34686668 1024 = (177785320275147/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25649 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34720541 1024 = (2778112239797/160000000000 : Rat) := hi_bits (certified_bits _ _ 25650 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b35 : blockOK 1024 34720541 34754447 = true := by
  have ha : logLo 34720541 1024 = (3555845034939/204800000000 : Rat) := lo_bits (certified_bits _ _ 25650 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34754447 1024 = (694555136011/40000000000 : Rat) := hi_bits (certified_bits _ _ 25651 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b36 : blockOK 1024 34754447 34788386 = true := by
  have ha : logLo 34754447 1024 = (177799183218753/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25651 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34788386 1024 = (1389218576269/80000000000 : Rat) := hi_bits (certified_bits _ _ 25653 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=602) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N602
