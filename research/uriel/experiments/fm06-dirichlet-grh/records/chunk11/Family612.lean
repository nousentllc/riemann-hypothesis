import SieveBridge
import C11Sum612
namespace FM06.C11.N612
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨612, (25940337/1048576 : Rat), (12970169/524288 : Rat), (65703421220637/10240000000000 : Rat), (25668106539/4000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (74823520134828697736839149794985051285922996117346463381268010602450552612099807632298424176434431587662715058303354683626927143131733502200343078824436434597079501786330513074947783021833870313759841940477693936274639827217660323653942960569735019328666494483622964013/15454860605659138211895872268301649994536175090021811450087536178681997055486515602235033955843938497765438501206319070891693712282452268401258416997697048621385439835251052043882757523038034968726294884885819425837658409990215778763476495751883760566218240000000000000 : Rat)⟩
def anchor := endpoints base 0 (1400698826451/80000000000 : Rat)
theorem core_eq : coreData 612 = base := by
  unfold coreData; simp only [show 612<NP by decide,ite_true,Sum612.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1466692597360+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,430011047451), (3,281502560942), (5,176317601196), (7,151241353160), (11,123239698983), (13,114349648433), (17,101523585044), (19,96689818386), (23,88994757750), (29,80596555815), (31,78355743699), (37,72761805839), (41,69734231298), (43,68382029119), (47,65939855641), (53,62802989040), (59,60156007212), (61,59357866220), (67,57187553163), (71,55891400395), (73,55283636005), (79,53596686547), (83,52573579834), (89,51167813226), (97,49495262051), (101,48730839941), (103,48369542865), (107,47665886221), (109,47331127536), (113,46685672516), (127,44658113557), (131,44136699537), (137,43397855259), (139,43163387423), (149,42049340515), (151,41838238845), (157,41234538002), (163,40657722371), (167,40295033629), (173,39764354815), (179,39264431713), (181,39104367091), (191,38328417573), (193,38182325527), (197,37894360466), (199,37752408926), (211,36940597255), (223,36191788396), (227,35956208244), (229,35839798113), (233,35614207940), (239,35279861715), (241,35173077307), (251,34650452861), (257,34349921494), (263,34059835840), (269,33775259178), (271,33683094006), (277,33414517698), (281,33239668328), (283,33150727089), (293,32731664845), (307,32174916085), (311,32022840755), (313,31949672079), (317,31799906758), (331,31298439103), (337,31090514899), (347,30759270285), (349,30696634761), (353,30567664008), (359,30378538646), (367,30131558091), (373,29952346627), (379,29779804382), (383,29662899884), (389,29493722785), (397,29274124143), (401,29170055790), (409,28955213227), (419,28702085394), (421,28651988870), (431,28404034626), (433,28354935408), (439,28213075035), (443,28116278494), (449,27976688408), (457,27795565316), (461,27710308026), (463,27663408021), (467,27574478693), (479,27319689451), (487,27150784580), (491,27069260742), (499,26907562744), (503,26831813261), (509,26712316801), (521,26484949106), (523,26445921959), (541,26116581661), (547,26011349373), (557,25836175991), (563,25732930427), (569,25634789105), (571,25597833513), (577,25500601423), (587,25340002907), (593,25244489821), (599,25149591981), (601,25118093472), (607,25023992674)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 39572131≤q) (hi : q<40155771) :
    sumDiv q (wList anchor) 0 ≤ 1466692597360 ∨ Ankeny.Checker.checkGen q 612=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88994757750 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  obtain ⟨k,rfl⟩ := d510510
  have hk : 77≤k ∧ k≤78 := by omega
  let j : Fin 2 := ⟨k-77,by omega⟩
  have tab : ∀ i : Fin 2, let z := 510510*(i.val+77);
      (decide (z < 39572131) || decide (40155771 ≤ z) || decide (sumDiv z ws 0 ≤ 1466692597360))=true := by decide +kernel
  have test := tab j
  have eq : j.val+77=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b169 : blockOK 1024 39572131 39610775 = true := by
  have ha : logLo 39572131 1024 = (179130025804929/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25843 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39610775 1024 = (1399615783981/80000000000 : Rat) := hi_bits (certified_bits _ _ 25845 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b170 : blockOK 1024 39610775 39649457 = true := by
  have ha : logLo 39610775 1024 = (35828777749707/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25845 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39649457 1024 = (2799339872209/160000000000 : Rat) := hi_bits (certified_bits _ _ 25846 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b171 : blockOK 1024 39649457 39688177 = true := by
  have ha : logLo 39649457 1024 = (89575410110169/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25846 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39688177 1024 = (2799556480703/160000000000 : Rat) := hi_bits (certified_bits _ _ 25848 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b172 : blockOK 1024 39688177 39726934 = true := by
  have ha : logLo 39688177 1024 = (22395585395493/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25848 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39726934 1024 = (55993295699/3200000000 : Rat) := hi_bits (certified_bits _ _ 25849 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b173 : blockOK 1024 39726934 39765729 = true := by
  have ha : logLo 39726934 1024 = (179171614635747/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25849 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39765729 1024 = (2799773089197/160000000000 : Rat) := hi_bits (certified_bits _ _ 25850 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b174 : blockOK 1024 39765729 39804562 = true := by
  have ha : logLo 39765729 1024 = (3583570922151/204800000000 : Rat) := lo_bits (certified_bits _ _ 25850 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39804562 1024 = (2799989697691/160000000000 : Rat) := hi_bits (certified_bits _ _ 25852 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b175 : blockOK 1024 39804562 39843433 = true := by
  have ha : logLo 39804562 1024 = (44798102262789/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25852 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39843433 1024 = (1400049000969/80000000000 : Rat) := hi_bits (certified_bits _ _ 25853 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b176 : blockOK 1024 39843433 39882342 = true := by
  have ha : logLo 39843433 1024 = (179199340522959/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25853 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39882342 1024 = (10938728947/625000000 : Rat) := hi_bits (certified_bits _ _ 25855 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b177 : blockOK 1024 39882342 39921289 = true := by
  have ha : logLo 39882342 1024 = (35842640693313/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25855 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39921289 1024 = (2800422914679/160000000000 : Rat) := hi_bits (certified_bits _ _ 25856 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b178 : blockOK 1024 39921289 39960274 = true := by
  have ha : logLo 39921289 1024 = (700078652103/40000000000 : Rat) := lo_bits (certified_bits _ _ 25856 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39960274 1024 = (2800639523173/160000000000 : Rat) := hi_bits (certified_bits _ _ 25858 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b179 : blockOK 1024 39960274 39999297 = true := by
  have ha : logLo 39960274 1024 = (89616998940987/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25858 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39999297 1024 = (140037391371/8000000000 : Rat) := hi_bits (certified_bits _ _ 25859 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b180 : blockOK 1024 39999297 40038358 = true := by
  have ha : logLo 39999297 1024 = (179240929353777/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25859 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40038358 1024 = (2800856131667/160000000000 : Rat) := hi_bits (certified_bits _ _ 25860 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b181 : blockOK 1024 40038358 40077457 = true := by
  have ha : logLo 40038358 1024 = (8962393041279/512000000000 : Rat) := lo_bits (certified_bits _ _ 25860 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40077457 1024 = (2801072740161/160000000000 : Rat) := hi_bits (certified_bits _ _ 25862 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b182 : blockOK 1024 40077457 40116595 = true := by
  have ha : logLo 40077457 1024 = (89630861884593/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25862 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40116595 1024 = (350147630551/20000000000 : Rat) := hi_bits (certified_bits _ _ 25863 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b183 : blockOK 1024 40116595 40155771 = true := by
  have ha : logLo 40116595 1024 = (179268655240989/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25863 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40155771 1024 = (1400698826451/80000000000 : Rat) := hi_bits (certified_bits _ _ 25865 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=612) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N612
