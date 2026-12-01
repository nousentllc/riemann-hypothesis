import SieveBridge
import C11Sum608
namespace FM06.C11.N608
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨608, (12927713/524288 : Rat), (25855427/1048576 : Rat), (65634106502607/10240000000000 : Rat), (102564121909/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (597781823908022073728662690183962752708375714442754605483275890750145921369795703982932996545100960285928653356331648056382867010485986572874411902377437311759071379160966429542595477922712308187945472659280198570325808926034514387925953913969999739739882864271354617479/123638884845273105695166978146413199956289400720174491600700289429455976443892124817880271646751507982123508009650552567133549698259618147210067335981576388971083518682008416351062060184304279749810359079086555406701267279921726230107811966015070084529745920000000000000 : Rat)⟩
def anchor := endpoints base 0 (2792191791907/160000000000 : Rat)
theorem core_eq : coreData 608 = base := by
  unfold coreData; simp only [show 608<NP by decide,ite_true,Sum608.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1458832446875+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,428927198343), (3,280786642023), (5,175867810275), (7,150852076001), (11,122917215945), (13,114048147660), (17,101252124606), (19,96429597243), (23,88752308582), (29,80373344916), (31,78137628161), (37,72556356952), (41,69535592546), (43,68186425686), (47,65749716509), (53,62619831492), (59,59978718666), (61,59182337456), (67,57016812337), (71,55723507156), (73,55117076887), (79,53433821483), (83,52412950950), (89,51010251547), (97,49341340880), (101,48578578012), (103,48218068899), (107,47515935454), (109,47181903576), (113,46537847229), (127,44514669892), (131,43994380750), (137,43257130764), (139,43023169755), (149,41911522121), (151,41700874160), (157,41098474669), (163,40522898678), (167,40160992527), (173,39631452902), (179,39132605957), (181,38972886625), (191,38198604239), (193,38052827291), (197,37765482173), (199,37623835684), (211,36813768706), (223,36066570135), (227,35831497512), (229,35715337833), (233,35490234466), (239,35156607179), (241,35050053363), (251,34528554875), (257,34228671042), (263,33939211039), (269,33655246994), (271,33563280597), (277,33295284648), (281,33120813156), (283,33032063100), (293,32613906973), (307,32058362550), (311,31906616683), (313,31833607222), (317,31684165960), (331,31183785391), (337,30976311812), (347,30645787094), (349,30583288430), (353,30454597885), (359,30265883856), (367,30019440471), (373,29840619482), (379,29668454248), (383,29551804178), (389,29382996376), (397,29163877642), (401,29060037838), (409,28845664348), (419,28593091781), (421,28543105105), (431,28295694385), (433,28246702767), (439,28105154329), (443,28008569841), (449,27869286583), (457,27688562236), (461,27603493663), (463,27556696354), (467,27467962742), (479,27213736178), (487,27045203925), (491,26963860419), (499,26802520083), (503,26726939100), (509,26607706946), (521,26380844002), (523,26341903190), (541,26013295033), (547,25908297302), (557,25733514140), (563,25630498785), (569,25532577143), (571,25495703434), (577,25398689035), (587,25238450146), (593,25143150993), (599,25048465756), (601,25017037826), (607,24923147916)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 37357618≤q) (hi : q<37908597) :
    sumDiv q (wList anchor) 0 ≤ 1458832446875 ∨ Ankeny.Checker.checkGen q 608=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 88752308582 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  obtain ⟨k,rfl⟩ := d510510
  have hk : 73≤k ∧ k≤74 := by omega
  let j : Fin 2 := ⟨k-73,by omega⟩
  have tab : ∀ i : Fin 2, let z := 510510*(i.val+73);
      (decide (z < 37357618) || decide (37908597 ≤ z) || decide (sumDiv z ws 0 ≤ 1458832446875))=true := by decide +kernel
  have test := tab j
  have eq : j.val+73=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b110 : blockOK 1024 37357618 37394100 = true := by
  have ha : logLo 37357618 1024 = (89270425350837/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25758 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37394100 1024 = (2790025706967/160000000000 : Rat) := hi_bits (certified_bits _ _ 25760 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b111 : blockOK 1024 37394100 37430617 = true := by
  have ha : logLo 37394100 1024 = (1115966960283/64000000000 : Rat) := lo_bits (certified_bits _ _ 25760 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37430617 1024 = (1395067005607/80000000000 : Rat) := hi_bits (certified_bits _ _ 25761 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b112 : blockOK 1024 37430617 37467170 = true := by
  have ha : logLo 37430617 1024 = (178561645117083/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25761 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37467170 1024 = (2790242315461/160000000000 : Rat) := hi_bits (certified_bits _ _ 25762 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b113 : blockOK 1024 37467170 37503759 = true := by
  have ha : logLo 37467170 1024 = (89284288294443/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25762 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37503759 1024 = (558091784791/32000000000 : Rat) := hi_bits (certified_bits _ _ 25764 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b114 : blockOK 1024 37503759 37540383 = true := by
  have ha : logLo 37503759 1024 = (44645609883123/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25764 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37540383 1024 = (1395283614101/80000000000 : Rat) := hi_bits (certified_bits _ _ 25765 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b115 : blockOK 1024 37540383 37577043 = true := by
  have ha : logLo 37540383 1024 = (35717874200859/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25765 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37577043 1024 = (348847979587/20000000000 : Rat) := hi_bits (certified_bits _ _ 25767 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b116 : blockOK 1024 37577043 37613739 = true := by
  have ha : logLo 37577043 1024 = (178603233947901/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25767 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37613739 1024 = (2790892140943/160000000000 : Rat) := hi_bits (certified_bits _ _ 25768 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b117 : blockOK 1024 37613739 37650471 = true := by
  have ha : logLo 37613739 1024 = (22326270677463/1280000000000 : Rat) := lo_bits (certified_bits _ _ 25768 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37650471 1024 = (2791108749437/160000000000 : Rat) := hi_bits (certified_bits _ _ 25770 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b118 : blockOK 1024 37650471 37687239 = true := by
  have ha : logLo 37650471 1024 = (17862402836331/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25770 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37687239 1024 = (697804263421/40000000000 : Rat) := hi_bits (certified_bits _ _ 25771 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b119 : blockOK 1024 37687239 37724042 = true := by
  have ha : logLo 37687239 1024 = (178630959835113/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25771 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37724042 1024 = (1395716831089/80000000000 : Rat) := hi_bits (certified_bits _ _ 25773 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b120 : blockOK 1024 37724042 37760881 = true := by
  have ha : logLo 37724042 1024 = (178644822778719/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25773 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37760881 1024 = (111661678657/6400000000 : Rat) := hi_bits (certified_bits _ _ 25774 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b121 : blockOK 1024 37760881 37797756 = true := by
  have ha : logLo 37760881 1024 = (89325877125261/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25774 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37797756 1024 = (174478141917/10000000000 : Rat) := hi_bits (certified_bits _ _ 25775 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b122 : blockOK 1024 37797756 37834667 = true := by
  have ha : logLo 37797756 1024 = (7146347428893/409600000000 : Rat) := lo_bits (certified_bits _ _ 25775 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37834667 1024 = (1395933439583/80000000000 : Rat) := hi_bits (certified_bits _ _ 25777 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b123 : blockOK 1024 37834667 37871614 = true := by
  have ha : logLo 37834667 1024 = (178672548665931/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25777 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37871614 1024 = (2791975183413/160000000000 : Rat) := hi_bits (certified_bits _ _ 25778 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b124 : blockOK 1024 37871614 37908597 = true := by
  have ha : logLo 37871614 1024 = (89339740068867/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25778 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 37908597 1024 = (2792191791907/160000000000 : Rat) := hi_bits (certified_bits _ _ 25780 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=608) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N608
