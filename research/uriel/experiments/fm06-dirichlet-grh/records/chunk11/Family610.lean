import SieveBridge
import C11Sum610
import Fallback11
namespace FM06.C11.N610
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨610, (6474479/262144 : Rat), (25897917/1048576 : Rat), (32834381930811/5120000000000 : Rat), (41047309613/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (37386644647346246155050788577259024833123536033387453117239750076110995173241621218717025956313747997286950520804450130600318567374408148723387405254606694125861508159617919117666106365364124612420032454785919582108541415014684922769912126774753201659579914880573854469/7727430302829569105947936134150824997268087545010905725043768089340998527743257801117516977921969248882719250603159535445846856141226134200629208498848524310692719917625526021941378761519017484363147442442909712918829204995107889381738247875941880283109120000000000000 : Rat)⟩
def anchor := endpoints base 0 (2796740570281/160000000000 : Rat)
theorem core_eq : coreData 610 = base := by
  unfold coreData; simp only [show 610<NP by decide,ite_true,Sum610.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1462818981359+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,429469349876), (3,281144697304), (5,176092788212), (7,151046776284), (11,123078496678), (13,114198930332), (17,101387877347), (19,96559726742), (23,88873546497), (29,80484957768), (31,78246691794), (37,72659083488), (41,69634912029), (43,68284226634), (47,65844783747), (53,62711405984), (59,60067357047), (61,59270095472), (67,57102175103), (71,55807445381), (73,55200347704), (79,53515244323), (83,52493255134), (89,51089021361), (97,49418289547), (101,48654696659), (103,48293793373), (107,47590897969), (109,47256502516), (113,46611746505), (127,44586377356), (131,44065525524), (137,43327478039), (139,43093263504), (149,41980415716), (151,41769540804), (157,41166490361), (163,40590294292), (167,40227996682), (173,39697887233), (179,39198501991), (181,39038609943), (191,38263493663), (193,38117559103), (197,37829903892), (199,37688104820), (211,36877165163), (223,36129161148), (227,35893834666), (229,35777549715), (233,35552202856), (239,35218215971), (241,35111546817), (251,34589485150), (257,34289277437), (263,33999504499), (269,33715234042), (271,33623168224), (277,33354881996), (281,33180221501), (283,33091375823), (293,32672766486), (307,32116619698), (311,31964709047), (313,31891619952), (317,31742016609), (331,31241092326), (337,31033393366), (347,30702508588), (349,30639941473), (353,30511110782), (359,30322191025), (367,30075478975), (373,29896462691), (379,29724108895), (383,29607331576), (389,29438339071), (397,29218980315), (401,29115026202), (409,28900418110), (419,28647567832), (421,28597526217), (431,28349843660), (433,28300798228), (439,28159093779), (443,28062403237), (449,27922966524), (457,27742042751), (461,27656879793), (463,27610031124), (467,27521199628), (479,27266691651), (487,27097973042), (491,27016539346), (499,26855020134), (503,26779354878), (509,26659990539), (521,26432875156), (523,26393891166), (541,26064916849), (547,25959801811), (557,25784823492), (563,25681693005), (569,25583661497), (571,25546746837), (577,25449623567), (587,25289204822), (593,25193798678), (599,25099007114), (601,25067543888), (607,24973548510)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 38467703≤q) (hi : q<38996972) :
    sumDiv q (wList anchor) 0 ≤ 1462818981359 ∨ Ankeny.Checker.checkGen q 610=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88873546497 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  obtain ⟨k,rfl⟩ := d510510
  have hk : 75≤k ∧ k≤76 := by omega
  let j : Fin 2 := ⟨k-75,by omega⟩
  have tab : ∀ i : Fin 2, let z := 510510*(i.val+75);
      (decide (z < 38467703) || decide (38996972 ≤ z) || decide (sumDiv z ws 0 ≤ 1462818981359) || (z == 38798760))=true := by decide +kernel
  have test := tab j
  have eq : j.val+75=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  rcases test with pass | eqQ
  · exact .inl pass
  · apply Or.inr; rw [eqQ]; exact Q38798760.fallback
theorem b140 : blockOK 1024 38467703 38505269 = true := by
  have ha : logLo 38467703 1024 = (178838903989203/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25801 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38505269 1024 = (698670697397/40000000000 : Rat) := hi_bits (certified_bits _ _ 25803 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b141 : blockOK 1024 38505269 38542871 = true := by
  have ha : logLo 38505269 1024 = (178852766932809/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25803 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38542871 1024 = (558958218767/32000000000 : Rat) := hi_bits (certified_bits _ _ 25804 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b142 : blockOK 1024 38542871 38580510 = true := by
  have ha : logLo 38542871 1024 = (44714924601153/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25804 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38580510 1024 = (2795007702329/160000000000 : Rat) := hi_bits (certified_bits _ _ 25806 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b143 : blockOK 1024 38580510 38618186 = true := by
  have ha : logLo 38580510 1024 = (89436780674109/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25806 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38618186 1024 = (174694750411/10000000000 : Rat) := hi_bits (certified_bits _ _ 25807 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b144 : blockOK 1024 38618186 38655899 = true := by
  have ha : logLo 38618186 1024 = (178880492820021/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25807 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38655899 1024 = (279533261507/16000000000 : Rat) := hi_bits (certified_bits _ _ 25809 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b145 : blockOK 1024 38655899 38693648 = true := by
  have ha : logLo 38655899 1024 = (178894355763627/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25809 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38693648 1024 = (2795440919317/160000000000 : Rat) := hi_bits (certified_bits _ _ 25810 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b146 : blockOK 1024 38693648 38731434 = true := by
  have ha : logLo 38693648 1024 = (17890128723543/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25810 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38731434 1024 = (698887305891/40000000000 : Rat) := hi_bits (certified_bits _ _ 25811 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b147 : blockOK 1024 38731434 38769257 = true := by
  have ha : logLo 38731434 1024 = (178908218707233/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25811 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38769257 1024 = (1397882916029/80000000000 : Rat) := hi_bits (certified_bits _ _ 25813 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b148 : blockOK 1024 38769257 38807117 = true := by
  have ha : logLo 38769257 1024 = (178922081650839/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25813 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38807117 1024 = (559174827261/32000000000 : Rat) := hi_bits (certified_bits _ _ 25814 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b149 : blockOK 1024 38807117 38845014 = true := by
  have ha : logLo 38807117 1024 = (89464506561321/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25814 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38845014 1024 = (2796090744799/160000000000 : Rat) := hi_bits (certified_bits _ _ 25816 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b150 : blockOK 1024 38845014 38882948 = true := by
  have ha : logLo 38845014 1024 = (22367859508281/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25816 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38882948 1024 = (1398099524523/80000000000 : Rat) := hi_bits (certified_bits _ _ 25817 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b151 : blockOK 1024 38882948 38920919 = true := by
  have ha : logLo 38882948 1024 = (178949807538051/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25817 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38920919 1024 = (139820782877/8000000000 : Rat) := hi_bits (certified_bits _ _ 25819 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b152 : blockOK 1024 38920919 38958927 = true := by
  have ha : logLo 38920919 1024 = (178963670481657/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25819 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38958927 1024 = (2796523961787/160000000000 : Rat) := hi_bits (certified_bits _ _ 25820 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b153 : blockOK 1024 38958927 38996972 = true := by
  have ha : logLo 38958927 1024 = (8948530097673/512000000000 : Rat) := lo_bits (certified_bits _ _ 25820 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 38996972 1024 = (2796740570281/160000000000 : Rat) := hi_bits (certified_bits _ _ 25822 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N610
