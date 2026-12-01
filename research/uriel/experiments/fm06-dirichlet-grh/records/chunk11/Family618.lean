import SieveBridge
import C11Sum618
namespace FM06.C11.N618
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨618, (13033593/524288 : Rat), (26067187/1048576 : Rat), (65800461825879/10240000000000 : Rat), (514120260509/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (14178338745730565053016315674057120952588526986273767527945490068817377085821315534328677755887664161133893012440448823290351422395201508331848844485866962225639901624280533332626913440138533836182216702772683877738576202441207449950483702621969498100584526607041353872036999/2922676416566502456820734352594659181291733339361569774231779010518641804161582708796468388906625131281670957682377602655863643776590689703496179867642987713314511219964244077544690216560484311953313988828199754529872500742454701029850421849886613902557814475520000000000000 : Rat)⟩
def anchor := endpoints base 0 (2814935683777/160000000000 : Rat)
theorem core_eq : coreData 618 = base := by
  unfold coreData; simp only [show 618<NP by decide,ite_true,Sum618.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1478711592780+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,431595780229), (3,282540683806), (5,176973433852), (7,151807462354), (11,123706878567), (13,114785783816), (17,101915311916), (19,97064944272), (23,89343654526), (29,80917090981), (31,78668774590), (37,73056194902), (41,70018608050), (43,68661945315), (47,66211746182), (53,63064634832), (59,60409048261), (61,59608329516), (67,57431004756), (71,56130685311), (73,55520969422), (79,53828619522), (83,52802245601), (89,51392000142), (97,49714137160), (101,48947295948), (103,48584849624), (107,47878973922), (109,47543156221), (113,46895664144), (127,44861729866), (131,44338680536), (137,43597519243), (139,43362314841), (149,42244784276), (151,42033024302), (157,41427434945), (163,40848821867), (167,40484998075), (173,39952668827), (179,39451186550), (181,39290621620), (191,38512258952), (193,38365710698), (197,38076848500), (199,37934455724), (211,37120121534), (223,36368985990), (227,36132672655), (229,36015900866), (233,35789607501), (239,35454223721), (241,35347106362), (251,34822857392), (257,34521392204), (263,34230404449), (269,33944945108), (271,33852493506), (277,33583080811), (281,33407687003), (283,33318470647), (293,32898103467), (307,32339621366), (311,32187071967), (313,32113674034), (317,31963442696), (331,31460411975), (337,31251840256), (347,30919561087), (349,30856728728), (353,30727355525), (359,30537639421), (367,30289887713), (373,30110115702), (379,29937032084), (383,29819762660), (389,29650055681), (397,29429768551), (401,29325372061), (409,29109857152), (419,28855932975), (421,28805678977), (431,28556945883), (433,28507692544), (439,28365385102), (443,28268285003), (449,28128255458), (457,27946561265), (461,27861033415), (463,27813986594), (467,27724777164), (479,27469182306), (487,27299744376), (491,27217962473), (499,27055752817), (503,26979762012), (509,26859887680), (521,26631798022), (523,26592647548), (541,26262260648), (547,26156693041), (557,25980962146), (563,25877387743), (569,25778932383), (571,25741860099), (577,25644316937), (587,25483204720), (593,25387386158), (599,25292184826), (601,25260585584), (607,25166183846), (613,25076742223), (617,25014510409)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 43079335≤q) (hi : q<43714704) :
    sumDiv q (wList anchor) 0 ≤ 1478711592780 ∨ Ankeny.Checker.checkGen q 618=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89343654526 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 43079335) || decide (43714704 ≤ z) || decide (sumDiv z ws 0 ≤ 1478711592780))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b256 : blockOK 1024 43079335 43121404 = true := by
  have ha : logLo 43079335 1024 = (180003391252107/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25969 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43121404 1024 = (2812769598837/160000000000 : Rat) := hi_bits (certified_bits _ _ 25970 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b257 : blockOK 1024 43121404 43163514 = true := by
  have ha : logLo 43121404 1024 = (18001032272391/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25970 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43163514 1024 = (2812986207331/160000000000 : Rat) := hi_bits (certified_bits _ _ 25972 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b258 : blockOK 1024 43163514 43205665 = true := by
  have ha : logLo 43163514 1024 = (45006046416879/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25972 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43205665 1024 = (1406547255789/80000000000 : Rat) := hi_bits (certified_bits _ _ 25973 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b259 : blockOK 1024 43205665 43247858 = true := by
  have ha : logLo 43205665 1024 = (180031117139319/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25973 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43247858 1024 = (112528112633/6400000000 : Rat) := hi_bits (certified_bits _ _ 25974 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b260 : blockOK 1024 43247858 43290092 = true := by
  have ha : logLo 43247858 1024 = (90019024305561/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25974 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43290092 1024 = (2813419424319/160000000000 : Rat) := hi_bits (certified_bits _ _ 25976 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b261 : blockOK 1024 43290092 43332367 = true := by
  have ha : logLo 43290092 1024 = (22506488944341/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25976 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43332367 1024 = (1406763864283/80000000000 : Rat) := hi_bits (certified_bits _ _ 25977 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b262 : blockOK 1024 43332367 43374683 = true := by
  have ha : logLo 43332367 1024 = (180058843026531/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25977 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43374683 1024 = (140687216853/8000000000 : Rat) := hi_bits (certified_bits _ _ 25979 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b263 : blockOK 1024 43374683 43417041 = true := by
  have ha : logLo 43374683 1024 = (180072705970137/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25979 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43417041 1024 = (2813852641307/160000000000 : Rat) := hi_bits (certified_bits _ _ 25980 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b264 : blockOK 1024 43417041 43459440 = true := by
  have ha : logLo 43417041 1024 = (9003981872097/512000000000 : Rat) := lo_bits (certified_bits _ _ 25980 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43459440 1024 = (2814069249801/160000000000 : Rat) := hi_bits (certified_bits _ _ 25982 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b265 : blockOK 1024 43459440 43501880 = true := by
  have ha : logLo 43459440 1024 = (90046750192773/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25982 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43501880 1024 = (21985762141/1250000000 : Rat) := hi_bits (certified_bits _ _ 25983 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b266 : blockOK 1024 43501880 43544362 = true := by
  have ha : logLo 43501880 1024 = (180100431857349/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25983 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43544362 1024 = (1407197081271/80000000000 : Rat) := hi_bits (certified_bits _ _ 25985 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b267 : blockOK 1024 43544362 43586885 = true := by
  have ha : logLo 43544362 1024 = (36022858960191/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25985 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43586885 1024 = (2814502466789/160000000000 : Rat) := hi_bits (certified_bits _ _ 25986 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b268 : blockOK 1024 43586885 43629450 = true := by
  have ha : logLo 43586885 1024 = (90060613136379/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25986 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43629450 1024 = (703652692759/40000000000 : Rat) := hi_bits (certified_bits _ _ 25987 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b269 : blockOK 1024 43629450 43672056 = true := by
  have ha : logLo 43629450 1024 = (180128157744561/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25987 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43672056 1024 = (281482737953/16000000000 : Rat) := hi_bits (certified_bits _ _ 25989 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b270 : blockOK 1024 43672056 43714704 = true := by
  have ha : logLo 43672056 1024 = (180142020688167/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25989 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 43714704 1024 = (2814935683777/160000000000 : Rat) := hi_bits (certified_bits _ _ 25990 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=618) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N618
