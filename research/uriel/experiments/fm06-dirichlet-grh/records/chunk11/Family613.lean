import SieveBridge
import C11Sum613
namespace FM06.C11.N613
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨613, (12980761/524288 : Rat), (25961523/1048576 : Rat), (65717284164243/10240000000000 : Rat), (513470435027/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (11470534562222883591959339619917067983067988363839426745621946546655475060557558615758141890153855479782333151457941254975831197824135596074662157288880640885835865665621120085256434982792844233613828775984778022103477274556713593556168310117604323682843023464703957434461/2368457387817262930973042425117227861662668832545842604725914919383016048753308516042518953733083574782553450309868397614152061407285810132492852404897072701227318654752223725725032590405578858957304691108751827009621151331000568095502772973976186306772945280000000000000 : Rat)⟩
def anchor := endpoints base 0 (1401781868921/80000000000 : Rat)
theorem core_eq : coreData 613 = base := by
  unfold coreData; simp only [show 613<NP by decide,ite_true,Sum613.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1468796481276+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,430262935659), (3,281664287908), (5,176421150978), (7,151330167994), (11,123312305221), (13,114417180312), (17,101583871687), (19,96747401670), (23,89048077413), (29,80645276682), (31,78403250469), (37,72806301401), (41,69777113342), (43,68424193057), (47,65980729136), (53,62842218719), (59,60193858930), (61,59395305988), (67,57223873025), (71,55927056032), (73,55318980775), (79,53631172176), (83,52607546399), (89,51201069165), (97,49527676748), (101,48762872208), (103,48401393291), (107,47697386467), (109,47362460599), (113,46716684335), (127,44688122261), (131,44166451452), (137,43427243603), (139,43192660195), (149,42078067855), (151,41866863286), (157,41262867130), (163,40685770985), (167,40322904988), (173,39791969107), (179,39291803130), (181,39131660560), (191,38355335975), (193,38209172982), (197,37921068564), (199,37779048564), (211,36966845902), (223,36217676965), (227,35981983397), (229,35865517376), (233,35639818447), (239,35305312106), (241,35198476256), (251,34675601274), (257,34374926055), (263,34084701495), (269,33799989151), (271,33707779940), (277,33439074997), (281,33264141947), (283,33175158547), (293,32755895948), (307,32198881457), (311,32046733490), (313,31973529628), (317,31823693007), (331,31321986292), (337,31113963211), (347,30782560573), (349,30719894926), (353,30590862788), (359,30401647335), (367,30154549291), (373,29975252430), (379,29802627652), (383,29685667678), (389,29516409953), (397,29296706589), (401,29192588229), (409,28977643623), (419,28724394758), (421,28674274325), (431,28426201953), (433,28377079383), (439,28235151174), (443,28138308707), (449,27998652048), (457,27817442444), (461,27732144067), (463,27685221923), (467,27596250244), (479,27341339068), (487,27172353680), (491,27090790830), (499,26929015550), (503,26853229515), (509,26733676068), (521,26506199369), (523,26467153662), (541,26137655572), (547,26032372723), (557,25857115403), (563,25753820353), (569,25655631684), (571,25618658634), (577,25521379690), (587,25360703871), (593,25265144858), (599,25170201421), (601,25138687785), (607,25044541814), (613,24955343586)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 40155771≤q) (hi : q<40708267) :
    sumDiv q (wList anchor) 0 ≤ 1468796481276 ∨ Ankeny.Checker.checkGen q 613=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89048077413 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 40155771) || decide (40708267 ≤ z) || decide (sumDiv z ws 0 ≤ 1468796481276))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b184 : blockOK 1024 40155771 40194985 = true := by
  have ha : logLo 40155771 1024 = (35856503636919/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25865 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40194985 1024 = (2801505957149/160000000000 : Rat) := hi_bits (certified_bits _ _ 25866 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b185 : blockOK 1024 40194985 40234237 = true := by
  have ha : logLo 40194985 1024 = (89644724828199/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25866 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40234237 1024 = (2801722565643/160000000000 : Rat) := hi_bits (certified_bits _ _ 25868 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b186 : blockOK 1024 40234237 40273528 = true := by
  have ha : logLo 40234237 1024 = (44825828150001/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25868 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40273528 1024 = (280183086989/16000000000 : Rat) := hi_bits (certified_bits _ _ 25869 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b187 : blockOK 1024 40273528 40312857 = true := by
  have ha : logLo 40273528 1024 = (179310244071807/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25869 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40312857 1024 = (175127967399/10000000000 : Rat) := hi_bits (certified_bits _ _ 25871 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b188 : blockOK 1024 40312857 40352225 = true := by
  have ha : logLo 40312857 1024 = (179324107015413/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25871 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40352225 1024 = (2802155782631/160000000000 : Rat) := hi_bits (certified_bits _ _ 25872 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b189 : blockOK 1024 40352225 40391631 = true := by
  have ha : logLo 40352225 1024 = (11208189905451/640000000000 : Rat) := lo_bits (certified_bits _ _ 25872 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40391631 1024 = (1401132043439/80000000000 : Rat) := hi_bits (certified_bits _ _ 25873 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b190 : blockOK 1024 40391631 40431075 = true := by
  have ha : logLo 40391631 1024 = (179337969959019/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25873 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40431075 1024 = (700620173843/40000000000 : Rat) := hi_bits (certified_bits _ _ 25875 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b191 : blockOK 1024 40431075 40470558 = true := by
  have ha : logLo 40431075 1024 = (1434814663221/81920000000 : Rat) := lo_bits (certified_bits _ _ 25875 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40470558 1024 = (2802588999619/160000000000 : Rat) := hi_bits (certified_bits _ _ 25876 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b192 : blockOK 1024 40470558 40510080 = true := by
  have ha : logLo 40470558 1024 = (44839691093607/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25876 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40510080 1024 = (2802805608113/160000000000 : Rat) := hi_bits (certified_bits _ _ 25878 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b193 : blockOK 1024 40510080 40549640 = true := by
  have ha : logLo 40510080 1024 = (89686313659017/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25878 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40549640 1024 = (70072847809/4000000000 : Rat) := hi_bits (certified_bits _ _ 25879 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b194 : blockOK 1024 40549640 40589239 = true := by
  have ha : logLo 40549640 1024 = (179379558789837/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25879 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40589239 1024 = (1401565260427/80000000000 : Rat) := hi_bits (certified_bits _ _ 25881 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b195 : blockOK 1024 40589239 40628876 = true := by
  have ha : logLo 40589239 1024 = (179393421733443/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25881 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40628876 1024 = (2803238825101/160000000000 : Rat) := hi_bits (certified_bits _ _ 25882 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b196 : blockOK 1024 40628876 40668552 = true := by
  have ha : logLo 40628876 1024 = (89700176602623/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25882 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40668552 1024 = (560691086719/32000000000 : Rat) := hi_bits (certified_bits _ _ 25884 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b197 : blockOK 1024 40668552 40708267 = true := by
  have ha : logLo 40668552 1024 = (44853554037213/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25884 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40708267 1024 = (1401781868921/80000000000 : Rat) := hi_bits (certified_bits _ _ 25885 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=613) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N613
