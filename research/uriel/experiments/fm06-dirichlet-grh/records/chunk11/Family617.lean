import SieveBridge
import C11Sum617
namespace FM06.C11.N617
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨617, (26046087/1048576 : Rat), (3255761/131072 : Rat), (65786598882273/10240000000000 : Rat), (257005978131/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (7086795098224833600164794894309731557479246862378644144806035386451278209585757373472171607219873980418371041762578101080562934505849678125016566563035672067001490824985873128965992399196320286983308292111395897401198793275524034155830438902364977603281461742297183937486187/1461338208283251228410367176297329590645866669680784887115889505259320902080791354398234194453312565640835478841188801327931821888295344851748089933821493856657255609982122038772345108280242155976656994414099877264936250371227350514925210924943306951278907237760000000000000 : Rat)⟩
def anchor := endpoints base 0 (281266129459/16000000000 : Rat)
theorem core_eq : coreData 617 = base := by
  unfold coreData; simp only [show 617<NP by decide,ite_true,Sum617.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1476714304216+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,431344485973), (3,282379223899), (5,176870103727), (7,151718815401), (11,123634384154), (13,114718346493), (17,101855095494), (19,97007422249), (23,89290382174), (29,80868402649), (31,78621296518), (37,73011718638), (41,69975740357), (43,68619793545), (47,66170880968), (53,63025408564), (59,60371195939), (61,59570887965), (67,57394679917), (71,56095022834), (73,55485616945), (79,53794123819), (83,52768267550), (89,51358730806), (97,49681706840), (101,48915247062), (103,48552982103), (107,47847455685), (109,47511804738), (113,46864633088), (127,44831699432), (131,44308906264), (137,43568107664), (139,43333018553), (149,42216032130), (151,42004374817), (157,41399080082), (163,40820746878), (167,40457099932), (173,39925027177), (179,39423787232), (181,39263300075), (191,38485311656), (193,38338834192), (197,38050111048), (199,37907786587), (211,37093842560), (223,36343066346), (227,36106866193), (229,35990150179), (233,35763965346), (239,35428741361), (241,35321675339), (251,34797676407), (257,34496354789), (263,34205505669), (269,33920181750), (271,33827774104), (277,33558489797), (281,33383179509), (283,33294005238), (293,32873838037), (307,32315621176), (311,32163144281), (313,32089781469), (317,31939621303), (331,31436829216), (337,31228356203), (347,30896234781), (349,30833432491), (353,30704120569), (359,30514494402), (367,30266859984), (373,30087173227), (379,29914172002), (383,29796957963), (389,29627331477), (397,29407148898), (401,29302802329), (409,29087389302), (419,28833585960), (421,28783355833), (431,28534740682), (433,28485510659), (439,28343270946), (443,28246216704), (449,28106253629), (457,27924645815), (461,27839158986), (463,27792134273), (467,27702967132), (479,27447494022), (487,27278136490), (491,27196393542), (499,27034261055), (503,26958306746), (509,26838489320), (521,26610508508), (523,26571376568), (541,26241147237), (547,26135630119), (557,25959983046), (563,25856458061), (569,25758049981), (571,25720995134), (577,25623498761), (587,25462463741), (593,25366691043), (599,25271535247), (601,25239951113), (607,25145594490), (613,25056195901), (617,24993993793)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 42494658≤q) (hi : q<43079335) :
    sumDiv q (wList anchor) 0 ≤ 1476714304216 ∨ Ankeny.Checker.checkGen q 617=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89290382174 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 42494658) || decide (43079335 ≤ z) || decide (sumDiv z ws 0 ≤ 1476714304216))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b242 : blockOK 1024 42494658 42536156 = true := by
  have ha : logLo 42494658 1024 = (44964457586061/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25948 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42536156 1024 = (2810603513897/160000000000 : Rat) := hi_bits (certified_bits _ _ 25950 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b243 : blockOK 1024 42536156 42577695 = true := by
  have ha : logLo 42536156 1024 = (3597433865757/204800000000 : Rat) := lo_bits (certified_bits _ _ 25950 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42577695 1024 = (87834744317/5000000000 : Rat) := hi_bits (certified_bits _ _ 25951 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b244 : blockOK 1024 42577695 42619274 = true := by
  have ha : logLo 42577695 1024 = (179878624759653/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25951 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42619274 1024 = (1405464213319/80000000000 : Rat) := hi_bits (certified_bits _ _ 25953 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b245 : blockOK 1024 42619274 42660894 = true := by
  have ha : logLo 42619274 1024 = (179892487703259/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25953 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42660894 1024 = (562207346177/32000000000 : Rat) := hi_bits (certified_bits _ _ 25954 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b246 : blockOK 1024 42660894 42702555 = true := by
  have ha : logLo 42660894 1024 = (89949709587531/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25954 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42702555 1024 = (2811253339379/160000000000 : Rat) := hi_bits (certified_bits _ _ 25956 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b247 : blockOK 1024 42702555 42744256 = true := by
  have ha : logLo 42702555 1024 = (44978320529667/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25956 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42744256 1024 = (1405680821813/80000000000 : Rat) := hi_bits (certified_bits _ _ 25957 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b248 : blockOK 1024 42744256 42785998 = true := by
  have ha : logLo 42744256 1024 = (179920213590471/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25957 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42785998 1024 = (70289456303/4000000000 : Rat) := hi_bits (certified_bits _ _ 25959 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b249 : blockOK 1024 42785998 42827781 = true := by
  have ha : logLo 42785998 1024 = (179934076534077/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25959 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42827781 1024 = (2811686556367/160000000000 : Rat) := hi_bits (certified_bits _ _ 25960 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b250 : blockOK 1024 42827781 42869605 = true := by
  have ha : logLo 42827781 1024 = (4498525200147/256000000000 : Rat) := lo_bits (certified_bits _ _ 25960 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42869605 1024 = (1405897430307/80000000000 : Rat) := hi_bits (certified_bits _ _ 25961 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b251 : blockOK 1024 42869605 42911469 = true := by
  have ha : logLo 42869605 1024 = (179947939477683/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25961 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42911469 1024 = (703002867277/40000000000 : Rat) := hi_bits (certified_bits _ _ 25963 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b252 : blockOK 1024 42911469 42953374 = true := by
  have ha : logLo 42911469 1024 = (179961802421289/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25963 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42953374 1024 = (562423954671/32000000000 : Rat) := hi_bits (certified_bits _ _ 25964 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b253 : blockOK 1024 42953374 42995320 = true := by
  have ha : logLo 42953374 1024 = (44992183473273/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25964 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42995320 1024 = (2812336381849/160000000000 : Rat) := hi_bits (certified_bits _ _ 25966 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b254 : blockOK 1024 42995320 43037307 = true := by
  have ha : logLo 42995320 1024 = (89991298418349/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25966 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43037307 1024 = (175777792881/10000000000 : Rat) := hi_bits (certified_bits _ _ 25967 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b255 : blockOK 1024 43037307 43079335 = true := by
  have ha : logLo 43037307 1024 = (179989528308501/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25967 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43079335 1024 = (281266129459/16000000000 : Rat) := hi_bits (certified_bits _ _ 25969 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=617) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N617
