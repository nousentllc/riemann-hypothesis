import SieveBridge
import C11Sum603
import Fallback11
namespace FM06.C11.N603
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨603, (25748893/1048576 : Rat), (12874447/524288 : Rat), (65550928840971/10240000000000 : Rat), (512170784063/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (30723204150860454015330975877136666935877459005533889139805227589140207132038804852809142585631154941049991364775596234011231219834131925477983477090553048458127135200539516210509972516589547576061583061267297280584568878993768048160092456050660950278357917252311571/6365263840881028917584790884802985994454767335264337500036052791878911472605648930080326999935724257728763797860922187352427393856034706919793417214866988723799604544996314680347099474068383430282658519310469285765098191923482610693359347509013080958080000000000000 : Rat)⟩
def anchor := endpoints base 0 (111228461669/6400000000 : Rat)
theorem core_eq : coreData 603 = base := by
  unfold coreData; simp only [show 603<NP by decide,ite_true,Sum603.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1448910074948+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,427588530436), (3,279907726406), (5,175313397024), (7,150373174511), (11,122521601968), (13,113678678041), (17,100920064195), (19,96111525007), (23,88456342820), (29,80101291286), (31,77871903478), (37,72306357885), (41,69294042264), (43,67948639928), (47,65518705239), (53,62397470356), (59,59763624897), (61,58969421414), (67,56809820360), (71,55520036457), (73,54915255576), (79,53236565394), (83,52218457283), (89,50819545424), (97,49155127813), (101,48394411672), (103,48034874786), (107,47334619271), (109,47001483564), (113,46359151283), (127,44341371353), (131,43822467056), (137,43087179403), (139,42853842212), (149,41745145839), (151,41535055699), (157,40934256376), (163,40360203795), (167,39999259562), (173,39471119115), (179,38973593964), (181,38814298759), (191,38042062733), (193,37896672623), (197,37610088339), (199,37468816108), (211,36660889017), (223,35915664611), (227,35681214123), (229,35565361365), (233,35340854699), (239,35008108097), (241,34901836848), (251,34381717386), (257,34082626374), (263,33793932304), (269,33510717872), (271,33418994717), (277,33151709018), (281,32977699895), (283,32889183575), (293,32472135832), (307,31918063962), (311,31766720868), (313,31693906142), (317,31544860887), (331,31045808626), (337,30838885425), (347,30509240030), (349,30446908624), (353,30318560207), (359,30130348383), (367,29884560663), (373,29706216274), (379,29534511297), (383,29418171591), (389,29249814387), (397,29031281157), (401,28927720338), (409,28713918786), (419,28462023515), (421,28412170790), (431,28165422665), (433,28116562180), (439,27975394058), (443,27879067900), (449,27740158564), (457,27559920150), (461,27475081715), (463,27428409401), (467,27339914177), (479,27086373165), (487,26918294645), (491,26837170776), (499,26676265960), (503,26600890313), (509,26481979864), (521,26255731480), (523,26216895693), (541,25889178605), (547,25784466357), (557,25610157942), (563,25507422625), (569,25409768352), (571,25372994091), (577,25276244569), (587,25116443148), (593,25021404169), (599,24926977438), (601,24895635315)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 34788386≤q) (hi : q<35301472) :
    sumDiv q (wList anchor) 0 ≤ 1448910074948 ∨ Ankeny.Checker.checkGen q 603=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88456342820 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1158≤k ∧ k≤1175 := by omega
  let j : Fin 18 := ⟨k-1158,by omega⟩
  have tab : ∀ i : Fin 18, let z := 30030*(i.val+1158);
      (decide (z < 34788386) || decide (35301472 ≤ z) || decide (sumDiv z ws 0 ≤ 1448910074948) || (z == 35225190))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1158=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  rcases test with pass | eqQ
  · exact .inl pass
  · apply Or.inr; rw [eqQ]; exact Q35225190.fallback
theorem b37 : blockOK 1024 34788386 34822359 = true := by
  have ha : logLo 34788386 1024 = (177813046162359/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25653 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34822359 1024 = (555709091357/32000000000 : Rat) := hi_bits (certified_bits _ _ 25654 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b38 : blockOK 1024 34822359 34856365 = true := by
  have ha : logLo 34822359 1024 = (88909988817081/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25654 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34856365 1024 = (2778762065279/160000000000 : Rat) := hi_bits (certified_bits _ _ 25656 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b39 : blockOK 1024 34856365 34890404 = true := by
  have ha : logLo 34856365 1024 = (22229230072221/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25656 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34890404 1024 = (1389435184763/80000000000 : Rat) := hi_bits (certified_bits _ _ 25657 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b40 : blockOK 1024 34890404 34924476 = true := by
  have ha : logLo 34890404 1024 = (177840772049571/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25657 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34924476 1024 = (138954348901/8000000000 : Rat) := hi_bits (certified_bits _ _ 25659 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b41 : blockOK 1024 34924476 34958581 = true := by
  have ha : logLo 34924476 1024 = (177854634993177/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25659 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34958581 1024 = (2779195282267/160000000000 : Rat) := hi_bits (certified_bits _ _ 25660 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b42 : blockOK 1024 34958581 34992720 = true := by
  have ha : logLo 34958581 1024 = (8893078323249/512000000000 : Rat) := lo_bits (certified_bits _ _ 25660 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 34992720 1024 = (2779411890761/160000000000 : Rat) := hi_bits (certified_bits _ _ 25662 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b43 : blockOK 1024 34992720 35026892 = true := by
  have ha : logLo 34992720 1024 = (88937714704293/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25662 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35026892 1024 = (43430003047/2500000000 : Rat) := hi_bits (certified_bits _ _ 25663 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b44 : blockOK 1024 35026892 35061097 = true := by
  have ha : logLo 35026892 1024 = (177882360880389/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25663 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35061097 1024 = (555925699851/32000000000 : Rat) := hi_bits (certified_bits _ _ 25664 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b45 : blockOK 1024 35061097 35095336 = true := by
  have ha : logLo 35061097 1024 = (2779520193003/160000000000 : Rat) := lo_bits (certified_bits _ _ 25664 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35095336 1024 = (2779845107749/160000000000 : Rat) := hi_bits (certified_bits _ _ 25666 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b46 : blockOK 1024 35095336 35129608 = true := by
  have ha : logLo 35095336 1024 = (88951577647899/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25666 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35129608 1024 = (694988352999/40000000000 : Rat) := hi_bits (certified_bits _ _ 25667 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b47 : blockOK 1024 35129608 35163914 = true := by
  have ha : logLo 35129608 1024 = (177910086767601/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25667 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35163914 1024 = (278017002049/16000000000 : Rat) := hi_bits (certified_bits _ _ 25669 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b48 : blockOK 1024 35163914 35198253 = true := by
  have ha : logLo 35163914 1024 = (177923949711207/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25669 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35198253 1024 = (2780278324737/160000000000 : Rat) := hi_bits (certified_bits _ _ 25670 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b49 : blockOK 1024 35198253 35232626 = true := by
  have ha : logLo 35198253 1024 = (17793088118301/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25670 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35232626 1024 = (2780494933231/160000000000 : Rat) := hi_bits (certified_bits _ _ 25672 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b50 : blockOK 1024 35232626 35267032 = true := by
  have ha : logLo 35232626 1024 = (22243093015827/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25672 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35267032 1024 = (1390301618739/80000000000 : Rat) := hi_bits (certified_bits _ _ 25673 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b51 : blockOK 1024 35267032 35301472 = true := by
  have ha : logLo 35267032 1024 = (177951675598419/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25673 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 35301472 1024 = (111228461669/6400000000 : Rat) := hi_bits (certified_bits _ _ 25674 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N603
