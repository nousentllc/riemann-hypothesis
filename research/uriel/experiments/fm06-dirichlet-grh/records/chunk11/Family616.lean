import SieveBridge
import C11Sum616
namespace FM06.C11.N616
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨616, (26024971/1048576 : Rat), (6506243/262144 : Rat), (65772735938667/10240000000000 : Rat), (102780730403/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (183713136242319015859515973181417904844535178273827928762885450600348317148565295791404258443661917859491450306048391510012164466128208797200114299397343175740401676155736142851689427545720612832176635818265302725669012656687256722840405784475236254723552977991916089089501/37895318205076206895568678801875645786602701320733481675614638710128256780052936256680303259729337196520855204957894361826432982516572962119885638478353163219637098476035579611600521446489261743316875057740029232153938421296009089528044367583618980908367124480000000000000 : Rat)⟩
def anchor := endpoints base 0 (2810386905403/160000000000 : Rat)
theorem core_eq : coreData 616 = base := by
  unfold coreData; simp only [show 616<NP by decide,ite_true,Sum616.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1474718564560+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,431093071473), (3,282217708324), (5,176766728753), (7,151630133827), (11,123561866192), (13,114650889033), (17,101794863743), (19,96949886666), (23,89237099017), (29,80819706433), (31,78573811319), (37,72967237104), (41,69932868372), (43,68577637913), (47,66130012660), (53,62986180164), (59,60333342279), (61,59533445309), (67,57358354602), (71,56059360251), (73,55450264533), (79,53759628648), (83,52734290310), (89,51325462659), (97,49649278148), (101,48883200001), (103,48521116502), (107,47815939544), (109,47480455436), (113,46833604374), (127,44801671833), (131,44279134950), (137,43538699216), (139,43303725452), (149,42187283427), (151,41975728821), (157,41370728845), (163,40792675641), (167,40429205622), (173,39897389473), (179,39396391967), (181,39235982618), (191,38458368609), (193,38311961966), (197,38023377936), (199,37881121818), (211,37067568119), (223,36317151382), (227,36081064457), (229,35964404241), (233,35738327985), (239,35403263857), (241,35296249194), (251,34772500398), (257,34471322406), (263,34180611974), (269,33895423530), (271,33803059855), (277,33533903985), (281,33358677249), (283,33269545077), (293,32849577929), (307,32291626407), (311,32139222041), (313,32065894363), (317,31915805394), (331,31413252025), (337,31204877751), (347,30872914131), (349,30810141922), (353,30680891301), (359,30491355101), (367,30243838012), (373,30064236538), (379,29891317734), (383,29774159098), (389,29604613131), (397,29384535136), (401,29280238506), (409,29064927392), (419,28811244926), (421,28761038676), (431,28512541504), (433,28463334805), (439,28321162841), (443,28224154471), (449,28084257886), (457,27902736477), (461,27817290682), (463,27770288083), (467,27681163243), (479,27425811919), (487,27256534808), (491,27174830826), (499,27012775531), (503,26936857729), (509,26817097224), (521,26589225290), (523,26550111888), (541,26220040170), (547,26114573556), (557,25939010327), (563,25835534773), (569,25737173987), (571,25700136581), (577,25602687011), (587,25441729209), (593,25346002387), (599,25250892140), (601,25219323117), (607,25125011619), (613,25035656076)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 41877022≤q) (hi : q<42494658) :
    sumDiv q (wList anchor) 0 ≤ 1474718564560 ∨ Ankeny.Checker.checkGen q 616=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89237099017 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 41877022) || decide (42494658 ≤ z) || decide (sumDiv z ws 0 ≤ 1474718564560))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b227 : blockOK 1024 41877022 41917917 = true := by
  have ha : logLo 41877022 1024 = (179712269436381/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25927 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41917917 1024 = (2808220820463/160000000000 : Rat) := hi_bits (certified_bits _ _ 25928 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b228 : blockOK 1024 41917917 41958852 = true := by
  have ha : logLo 41917917 1024 = (22464900113523/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25928 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41958852 1024 = (2808437428957/160000000000 : Rat) := hi_bits (certified_bits _ _ 25930 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b229 : blockOK 1024 41958852 41999827 = true := by
  have ha : logLo 41958852 1024 = (17973306385179/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25930 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41999827 1024 = (702136433301/40000000000 : Rat) := hi_bits (certified_bits _ _ 25931 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b230 : blockOK 1024 41999827 42040842 = true := by
  have ha : logLo 41999827 1024 = (179739995323593/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25931 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42040842 1024 = (1404381170849/80000000000 : Rat) := hi_bits (certified_bits _ _ 25933 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b231 : blockOK 1024 42040842 42081897 = true := by
  have ha : logLo 42040842 1024 = (179753858267199/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25933 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42081897 1024 = (561774129189/32000000000 : Rat) := hi_bits (certified_bits _ _ 25934 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b232 : blockOK 1024 42081897 42122992 = true := by
  have ha : logLo 42081897 1024 = (89880394869501/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25934 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42122992 1024 = (175561184387/10000000000 : Rat) := hi_bits (certified_bits _ _ 25935 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b233 : blockOK 1024 42122992 42164127 = true := by
  have ha : logLo 42122992 1024 = (35953544242161/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25935 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42164127 1024 = (1404597779343/80000000000 : Rat) := hi_bits (certified_bits _ _ 25937 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b234 : blockOK 1024 42164127 42205302 = true := by
  have ha : logLo 42164127 1024 = (179781584154411/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25937 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42205302 1024 = (2809303862933/160000000000 : Rat) := hi_bits (certified_bits _ _ 25938 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b235 : blockOK 1024 42205302 42246518 = true := by
  have ha : logLo 42205302 1024 = (89894257813107/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25938 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42246518 1024 = (2809520471427/160000000000 : Rat) := hi_bits (certified_bits _ _ 25940 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b236 : blockOK 1024 42246518 42287774 = true := by
  have ha : logLo 42246518 1024 = (8990118928491/512000000000 : Rat) := lo_bits (certified_bits _ _ 25940 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42287774 1024 = (1404814387837/80000000000 : Rat) := hi_bits (certified_bits _ _ 25941 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b237 : blockOK 1024 42287774 42329070 = true := by
  have ha : logLo 42287774 1024 = (179809310041623/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25941 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42329070 1024 = (351230673021/20000000000 : Rat) := hi_bits (certified_bits _ _ 25943 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b238 : blockOK 1024 42329070 42370406 = true := by
  have ha : logLo 42329070 1024 = (179823172985229/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25943 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42370406 1024 = (561990737683/32000000000 : Rat) := hi_bits (certified_bits _ _ 25944 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b239 : blockOK 1024 42370406 42411783 = true := by
  have ha : logLo 42370406 1024 = (22478763057129/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25944 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42411783 1024 = (2810170296909/160000000000 : Rat) := hi_bits (certified_bits _ _ 25946 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b240 : blockOK 1024 42411783 42453200 = true := by
  have ha : logLo 42411783 1024 = (89921983700319/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25946 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42453200 1024 = (702569650289/40000000000 : Rat) := hi_bits (certified_bits _ _ 25947 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b241 : blockOK 1024 42453200 42494658 = true := by
  have ha : logLo 42453200 1024 = (179850898872441/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25947 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 42494658 1024 = (2810386905403/160000000000 : Rat) := hi_bits (certified_bits _ _ 25948 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=616) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N616
