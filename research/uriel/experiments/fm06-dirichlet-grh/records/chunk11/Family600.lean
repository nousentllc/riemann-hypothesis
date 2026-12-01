import SieveBridge
import C11Sum600
namespace FM06.C11.N600
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨600, (25684761/1048576 : Rat), (12842381/524288 : Rat), (1310048170767/204800000000 : Rat), (1023583438397/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (817081796777417472774908287422394319653196130678246020904961292442534369310061800695660141112334395542239007316907945453745105472801373295871892192559046904478349253952487294308682025061831731922263479892356070074864673811656884180190501961115364868216060041555561/169457939191508257373305580959813271067015436546138768719761804775478508422113781832421351079819614182462929726746680528517201833105749269079358860961517170683516926322697229426877856214798893318673105339380213930518421082821500451071130715714158561280000000000000 : Rat)⟩
def anchor := endpoints base 0 (2773780069917/160000000000 : Rat)
theorem core_eq : coreData 600 = base := by
  unfold coreData; simp only [show 600<NP by decide,ite_true,Sum600.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1442958395372+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,426791397601), (3,279386587281), (5,174983733291), (7,150088798362), (11,122287151676), (13,113459891883), (17,100723682450), (19,95923517448), (23,88281564559), (29,79940815355), (31,77715211236), (37,72159063871), (41,69151795094), (43,67808641001), (47,65382751105), (53,62266678638), (59,59637168582), (61,58844263682), (67,56688194739), (71,55400509497), (73,54796711490), (79,53120740997), (83,52104278112), (89,50707621401), (97,49045877998), (101,48286379591), (103,47927421253), (107,47228282634), (109,46895679966), (113,46254372929), (127,44239801171), (131,43721719677), (137,42987597765), (139,42754631154), (149,41647687220), (151,41437928199), (157,40838078802), (163,40264930217), (167,39904556864), (173,39377246363), (179,38880505272), (181,38721461659), (191,37950438945), (193,37805278222), (197,37519144992), (199,37378094585), (211,36571435556), (223,35827380644), (227,35593298674), (229,35477627683), (233,35253474458), (239,34921249274), (241,34815145363), (251,34295842262), (257,33997220482), (263,33708979690), (269,33426208727), (271,33334629481), (277,33067764008), (281,32894028415), (283,32805650289), (293,32389258109), (307,31836056931), (311,31684951964), (313,31612252406), (317,31463441210), (331,30965173984), (337,30758575956), (347,30429450110), (349,30367217568), (353,30239071240), (359,30051156053), (367,29805755536), (373,29627692602), (379,29456259466), (383,29340102965), (389,29172011795), (397,28953824224), (401,28850428169), (409,28636964120), (419,28385468637), (421,28335694962), (431,28089337786), (433,28040554658), (439,27899610952), (443,27803437142), (449,27664748378), (457,27484796608), (461,27400093994), (463,27353495347), (467,27265140693), (479,27012004010), (487,26844192989), (491,26763198629), (499,26602550573), (503,26527296048), (509,26408575202), (521,26182689103), (523,26143915188), (541,25816723240), (547,25712179241), (557,25538150537), (563,25435580196), (569,25338083494), (571,25301367754), (577,25204774305), (587,25045230605), (593,24950344871), (599,24856070384)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 33554432≤q) (hi : q<33784480) :
    sumDiv q (wList anchor) 0 ≤ 1442958395372 ∨ Ankeny.Checker.checkGen q 600=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88281564559 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  obtain ⟨k,rfl⟩ := d30030
  have hk : 1117≤k ∧ k≤1125 := by omega
  let j : Fin 9 := ⟨k-1117,by omega⟩
  have tab : ∀ i : Fin 9, let z := 30030*(i.val+1117);
      (decide (z < 33554432) || decide (33784480 ≤ z) || decide (sumDiv z ws 0 ≤ 1442958395372))=true := by decide +kernel
  have test := tab j
  have eq : j.val+1117=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b0 : blockOK 1024 33554432 33587200 = true := by
  have ha : logLo 33554432 1024 = (6931471803/400000000 : Rat) := lo_bits (certified_bits _ _ 25600 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33587200 1024 = (1386402665847/80000000000 : Rat) := hi_bits (certified_bits _ _ 25601 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b1 : blockOK 1024 33587200 33620000 = true := by
  have ha : logLo 33587200 1024 = (177452609628603/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25601 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33620000 1024 = (2772913635941/160000000000 : Rat) := hi_bits (certified_bits _ _ 25602 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b2 : blockOK 1024 33620000 33652832 = true := by
  have ha : logLo 33620000 1024 = (88729770550203/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25602 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33652832 1024 = (554626048887/32000000000 : Rat) := hi_bits (certified_bits _ _ 25604 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b3 : blockOK 1024 33652832 33685696 = true := by
  have ha : logLo 33652832 1024 = (44368351011003/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25604 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33685696 1024 = (1386619274341/80000000000 : Rat) := hi_bits (certified_bits _ _ 25605 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b4 : blockOK 1024 33685696 33718592 = true := by
  have ha : logLo 33685696 1024 = (35496067103163/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25605 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33718592 1024 = (346681894647/20000000000 : Rat) := hi_bits (certified_bits _ _ 25607 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b5 : blockOK 1024 33718592 33751520 = true := by
  have ha : logLo 33718592 1024 = (177494198459421/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25607 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33751520 1024 = (2773563461423/160000000000 : Rat) := hi_bits (certified_bits _ _ 25608 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b6 : blockOK 1024 33751520 33784480 = true := by
  have ha : logLo 33751520 1024 = (22187641241403/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25608 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 33784480 1024 = (2773780069917/160000000000 : Rat) := hi_bits (certified_bits _ _ 25610 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=600) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N600
