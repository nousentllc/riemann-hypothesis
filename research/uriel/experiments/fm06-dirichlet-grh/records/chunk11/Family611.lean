import SieveBridge
import C11Sum611
namespace FM06.C11.N611
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨611, (25919135/1048576 : Rat), (809973/32768 : Rat), (65689558277031/10240000000000 : Rat), (513253826533/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (878881738387284455039495401334489054648034496005276234542004976745722618364998655363475069833467737387881358183298867554923731382628835046049448063953608315451573990845847455052122047837563083261283296753953563261274039428606958883226018139748814787056071065175743811809/181594612116494873989776499152544387435800057307756284538528550099513465401966558326261648981166277348743902389174249082977401119318814153714786399722940321301278918064199861515622400895696910882533964897408378253592486317385035400470848825084634186653064320000000000000 : Rat)⟩
def anchor := endpoints base 0 (699753739867/40000000000 : Rat)
theorem core_eq : coreData 611 = base := by
  unfold coreData; simp only [show 611<NP by decide,ite_true,Sum611.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1464786822429+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,429759039147), (3,281340778397), (5,176214006616), (7,151152503747), (11,123167069227), (13,114282096444), (17,101463283095), (19,96632221564), (23,88941427303), (29,80547827080), (31,78308229817), (37,72717305020), (41,69691344973), (43,68339861332), (47,65898979063), (53,62763757238), (59,60118154165), (61,59320425357), (67,57151232833), (71,55855744659), (73,55248291306), (79,53562201456), (83,52539614087), (89,51134558483), (97,49462848988), (101,48698809503), (103,48337694364), (107,47634388076), (109,47299796659), (113,46654663044), (127,44628107694), (131,44106950584), (137,43368470052), (139,43134117841), (149,42020616621), (151,41809617898), (157,41206212502), (163,40629677512), (167,40267166105), (173,39736744473), (179,39237064354), (181,39077077714), (191,38301503425), (193,38155482356), (197,37867656711), (199,37725773662), (211,36914353144), (223,36165904510), (227,35930437821), (229,35814083601), (233,35588602230), (239,35254416183), (241,35147683238), (251,34625309427), (257,34324921968), (263,34034975273), (269,33750534344), (271,33658413228), (277,33389965604), (281,33215199945), (283,33126300883), (293,32707439069), (307,32150956135), (311,31998953467), (313,31925819991), (317,31776125995), (331,31274897483), (337,31067072191), (347,30735985655), (349,30673380265), (353,30544470919), (359,30355435678), (367,30108572650), (373,29929446613), (379,29756986929), (383,29640137924), (389,29471041477), (397,29251547592), (401,29147529262), (409,28932788774), (419,28679782012), (421,28629709404), (431,28381873324), (433,28332797466), (439,28191004950), (443,28094254349), (449,27954730856), (457,27773694301), (461,27688478111), (463,27641600252), (467,27552713288), (479,27298046017), (487,27129221684), (491,27047736870), (499,26886116177), (503,26810403257), (509,26690963800), (521,26463705141), (523,26424696558), (541,26095514097), (547,25990332384), (557,25815242963), (563,25712046897), (569,25613952936), (571,25577014806), (577,25479829584), (587,25319308392), (593,25223841244), (599,25128989012), (601,25097505635), (607,25003450021)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 38996972≤q) (hi : q<39572131) :
    sumDiv q (wList anchor) 0 ≤ 1464786822429 ∨ Ankeny.Checker.checkGen q 611=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88941427303 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  obtain ⟨k,rfl⟩ := d510510
  have hk : 76≤k ∧ k≤77 := by omega
  let j : Fin 2 := ⟨k-76,by omega⟩
  have tab : ∀ i : Fin 2, let z := 510510*(i.val+76);
      (decide (z < 38996972) || decide (39572131 ≤ z) || decide (sumDiv z ws 0 ≤ 1464786822429))=true := by decide +kernel
  have test := tab j
  have eq : j.val+76=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b154 : blockOK 1024 38996972 39035054 = true := by
  have ha : logLo 38996972 1024 = (89492232448533/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25822 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39035054 1024 = (87401527329/5000000000 : Rat) := hi_bits (certified_bits _ _ 25823 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b155 : blockOK 1024 39035054 39073174 = true := by
  have ha : logLo 39035054 1024 = (178991396368869/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25823 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39073174 1024 = (111878287151/6400000000 : Rat) := hi_bits (certified_bits _ _ 25824 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b156 : blockOK 1024 39073174 39111331 = true := by
  have ha : logLo 39073174 1024 = (5593697745021/320000000000 : Rat) := lo_bits (certified_bits _ _ 25824 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39111331 1024 = (2797173787269/160000000000 : Rat) := hi_bits (certified_bits _ _ 25826 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b157 : blockOK 1024 39111331 39149525 = true := by
  have ha : logLo 39111331 1024 = (89506095392139/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25826 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39149525 1024 = (699320522879/40000000000 : Rat) := hi_bits (certified_bits _ _ 25827 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b158 : blockOK 1024 39149525 39187756 = true := by
  have ha : logLo 39149525 1024 = (179019122256081/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25827 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39187756 1024 = (279749870001/16000000000 : Rat) := hi_bits (certified_bits _ _ 25829 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b159 : blockOK 1024 39187756 39226025 = true := by
  have ha : logLo 39187756 1024 = (179032985199687/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25829 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39226025 1024 = (2797607004257/160000000000 : Rat) := hi_bits (certified_bits _ _ 25830 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b160 : blockOK 1024 39226025 39264331 = true := by
  have ha : logLo 39226025 1024 = (17903991667149/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25830 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39264331 1024 = (2797823612751/160000000000 : Rat) := hi_bits (certified_bits _ _ 25832 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b161 : blockOK 1024 39264331 39302675 = true := by
  have ha : logLo 39264331 1024 = (22381722451887/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25832 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39302675 1024 = (1398965958499/80000000000 : Rat) := hi_bits (certified_bits _ _ 25833 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b162 : blockOK 1024 39302675 39341056 = true := by
  have ha : logLo 39302675 1024 = (179060711086899/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25833 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39341056 1024 = (699537131373/40000000000 : Rat) := hi_bits (certified_bits _ _ 25835 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b163 : blockOK 1024 39341056 39379475 = true := by
  have ha : logLo 39341056 1024 = (35814914806101/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25835 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39379475 1024 = (2798256829739/160000000000 : Rat) := hi_bits (certified_bits _ _ 25836 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b164 : blockOK 1024 39379475 39417931 = true := by
  have ha : logLo 39379475 1024 = (44770376375577/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25836 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39417931 1024 = (1399182566993/80000000000 : Rat) := hi_bits (certified_bits _ _ 25837 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b165 : blockOK 1024 39417931 39456425 = true := by
  have ha : logLo 39417931 1024 = (179088436974111/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25837 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39456425 1024 = (34982271781/2000000000 : Rat) := hi_bits (certified_bits _ _ 25839 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b166 : blockOK 1024 39456425 39494956 = true := by
  have ha : logLo 39456425 1024 = (179102299917717/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25839 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39494956 1024 = (2798690046727/160000000000 : Rat) := hi_bits (certified_bits _ _ 25840 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b167 : blockOK 1024 39494956 39533525 = true := by
  have ha : logLo 39494956 1024 = (2238865392369/128000000000 : Rat) := lo_bits (certified_bits _ _ 25840 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39533525 1024 = (2798906655221/160000000000 : Rat) := hi_bits (certified_bits _ _ 25842 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b168 : blockOK 1024 39533525 39572131 = true := by
  have ha : logLo 39533525 1024 = (89561547166563/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25842 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 39572131 1024 = (699753739867/40000000000 : Rat) := hi_bits (certified_bits _ _ 25843 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=611) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N611
