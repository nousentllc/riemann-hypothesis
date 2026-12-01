import SieveBridge
import C11Sum614
namespace FM06.C11.N614
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨614, (25982689/1048576 : Rat), (12991345/524288 : Rat), (16434519644913/2560000000000 : Rat), (205453156559/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (45897570290151004113644984454946611691109572416090146465805855188519050237705387081191196324450837471886126559110312815930157178020252507013550934555842297485429393785119076491453707382007102333223354089816616742751618080106384906686683975909836040482133195266918178598469/9473829551269051723892169700468911446650675330183370418903659677532064195013234064170075814932334299130213801239473590456608245629143240529971409619588290804909274619008894902900130361622315435829218764435007308038484605324002272382011091895904745227091781120000000000000 : Rat)⟩
def anchor := endpoints base 0 (701486607819/40000000000 : Rat)
theorem core_eq : coreData 614 = base := by
  unfold coreData; simp only [show 614<NP by decide,ite_true,Sum614.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1470658982912+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def ws : List (Nat × Nat) := [(2,430552290834), (3,281860232795), (5,176542249142), (7,151435806560), (11,123400822809), (13,114500301917), (17,101659247660), (19,96819872141), (23,89115942313), (29,80708139032), (31,78464783854), (37,72864523985), (41,69833550332), (43,68479833123), (47,66034932174), (53,62894580641), (59,60244669148), (61,59445649686), (67,57272946503), (71,55975372184), (73,55366941777), (79,53678148141), (83,52653925040), (89,51246627131), (97,49572258381), (101,48807007847), (103,48445317365), (107,47740900199), (109,47405778628), (113,46759625254), (127,44729878488), (131,44207902782), (137,43468262417), (139,43233541503), (149,42118296511), (151,41906968275), (157,41302617585), (163,40725182906), (167,40362103360), (173,39830855644), (179,39330395118), (181,39170158061), (191,38393375964), (193,38247126556), (197,37958851887), (199,37816747999), (211,37004064976), (223,36254451874), (227,36018618240), (229,35902083020), (233,35676249714), (239,35341544406), (241,35234644828), (251,34711458004), (257,34410603210), (263,34120205056), (269,33835322397), (271,33743057940), (277,33474191750), (281,33299153632), (283,33210116895), (293,32790602046), (307,32233251705), (311,32081011803), (313,32007763600), (317,31857836403), (331,31355825717), (337,31147676408), (347,30816072178), (349,30753368290), (353,30624257560), (359,30434926716), (367,30187677814), (373,30008271286), (379,29835540705), (383,29718509101), (389,29549147513), (397,29329309125), (401,29225126599), (409,29010049695), (419,28756644465), (421,28706493063), (431,28458267279), (433,28409114306), (439,28267098094), (443,28170195610), (449,28030452233), (457,27849129928), (461,27763778359), (463,27716827044), (467,27627799934), (479,27372729576), (487,27203638537), (491,27122024603), (499,26960147911), (503,26884314245), (509,26764685730), (521,26537065851), (523,26497995565), (541,26168289467), (547,26062939986), (557,25887571634), (563,25784211047), (569,25685959966), (571,25648963458), (577,25551622602), (587,25390844399), (593,25295224420), (599,25200220351), (601,25168686578), (607,25074480406), (613,24985225043)]
theorem wt : wList anchor = ws := by rw [table anchor (by decide)]; decide +kernel
theorem family (q : Nat) (lo : 40708267≤q) (hi : q<41308664) :
    sumDiv q (wList anchor) 0 ≤ 1470658982912 ∨ Ankeny.Checker.checkGen q 614=true := by
  have cnt := selected_count anchor (q:=q) (by omega) (by omega)
  rw [wt] at cnt ⊢
  by_cases h2 : 2 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h2).trans (by decide +kernel))
  by_cases h3 : 3 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h3).trans (by decide +kernel))
  have d6 : 6 ∣ q := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  by_cases h5 : 5 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h5).trans (by decide +kernel))
  have d30 : 30 ∣ q := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd d6 h5
  by_cases h7 : 7 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h7).trans (by decide +kernel))
  have d210 : 210 ∣ q := (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd d30 h7
  by_cases h11 : 11 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h11).trans (by decide +kernel))
  have d2310 : 2310 ∣ q := (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd d210 h11
  by_cases h13 : 13 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h13).trans (by decide +kernel))
  have d30030 : 30030 ∣ q := (show Nat.Coprime 2310 13 by decide).mul_dvd_of_dvd_of_dvd d2310 h13
  by_cases h17 : 17 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h17).trans (by decide +kernel))
  have d510510 : 510510 ∣ q := (show Nat.Coprime 30030 17 by decide).mul_dvd_of_dvd_of_dvd d30030 h17
  by_cases h19 : 19 ∣ q
  swap
  · exact Or.inl ((omit_bound ws 89115942313 cnt h19).trans (by decide +kernel))
  have d9699690 : 9699690 ∣ q := (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd d510510 h19
  obtain ⟨k,rfl⟩ := d9699690
  have hk : 4≤k ∧ k≤4 := by omega
  let j : Fin 1 := ⟨k-4,by omega⟩
  have tab : ∀ i : Fin 1, let z := 9699690*(i.val+4);
      (decide (z < 40708267) || decide (41308664 ≤ z) || decide (sumDiv z ws 0 ≤ 1470658982912))=true := by decide +kernel
  have test := tab j
  have eq : j.val+4=k := by dsimp [j]; omega
  dsimp only at test
  rw [eq] at test
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  simp only [Nat.not_lt.mpr lo,Nat.not_le_of_lt hi,false_or,or_self] at test
  exact .inl test
theorem b198 : blockOK 1024 40708267 40748021 = true := by
  have ha : logLo 40708267 1024 = (35884229524131/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25885 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40748021 1024 = (2803672042089/160000000000 : Rat) := hi_bits (certified_bits _ _ 25886 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b199 : blockOK 1024 40748021 40787813 = true := by
  have ha : logLo 40748021 1024 = (89714039546229/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25886 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40787813 1024 = (2803888650583/160000000000 : Rat) := hi_bits (certified_bits _ _ 25888 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b200 : blockOK 1024 40787813 40827644 = true := by
  have ha : logLo 40787813 1024 = (5607560688627/320000000000 : Rat) := lo_bits (certified_bits _ _ 25888 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40827644 1024 = (280399695483/16000000000 : Rat) := hi_bits (certified_bits _ _ 25889 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b201 : blockOK 1024 40827644 40867514 = true := by
  have ha : logLo 40827644 1024 = (179448873507867/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25889 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40867514 1024 = (701053390831/40000000000 : Rat) := hi_bits (certified_bits _ _ 25891 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b202 : blockOK 1024 40867514 40907423 = true := by
  have ha : logLo 40867514 1024 = (179462736451473/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25891 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40907423 1024 = (2804321867571/160000000000 : Rat) := hi_bits (certified_bits _ _ 25892 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b203 : blockOK 1024 40907423 40947371 = true := by
  have ha : logLo 40907423 1024 = (44867416980819/2560000000000 : Rat) := lo_bits (certified_bits _ _ 25892 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40947371 1024 = (560907695213/32000000000 : Rat) := hi_bits (certified_bits _ _ 25894 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b204 : blockOK 1024 40947371 40987358 = true := by
  have ha : logLo 40947371 1024 = (89741765433441/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25894 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 40987358 1024 = (350580847539/20000000000 : Rat) := hi_bits (certified_bits _ _ 25895 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b205 : blockOK 1024 40987358 41027384 = true := by
  have ha : logLo 40987358 1024 = (35898092467737/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25895 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41027384 1024 = (1402431694403/80000000000 : Rat) := hi_bits (certified_bits _ _ 25897 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b206 : blockOK 1024 41027384 41067449 = true := by
  have ha : logLo 41027384 1024 = (179504325282291/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25897 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41067449 1024 = (2804971693053/160000000000 : Rat) := hi_bits (certified_bits _ _ 25898 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b207 : blockOK 1024 41067449 41107553 = true := by
  have ha : logLo 41067449 1024 = (89755628377047/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25898 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41107553 1024 = (28050799973/1600000000 : Rat) := hi_bits (certified_bits _ _ 25899 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b208 : blockOK 1024 41107553 41147697 = true := by
  have ha : logLo 41107553 1024 = (179518188225897/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25899 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41147697 1024 = (1402648302897/80000000000 : Rat) := hi_bits (certified_bits _ _ 25901 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b209 : blockOK 1024 41147697 41187880 = true := by
  have ha : logLo 41147697 1024 = (179532051169503/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25901 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41187880 1024 = (2805404910041/160000000000 : Rat) := hi_bits (certified_bits _ _ 25902 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b210 : blockOK 1024 41187880 41228102 = true := by
  have ha : logLo 41187880 1024 = (89769491320653/5120000000000 : Rat) := lo_bits (certified_bits _ _ 25902 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41228102 1024 = (561124303707/32000000000 : Rat) := hi_bits (certified_bits _ _ 25904 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b211 : blockOK 1024 41228102 41268363 = true := by
  have ha : logLo 41228102 1024 = (11222052849057/640000000000 : Rat) := lo_bits (certified_bits _ _ 25904 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41268363 1024 = (1402864911391/80000000000 : Rat) := hi_bits (certified_bits _ _ 25905 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b212 : blockOK 1024 41268363 41308664 = true := by
  have ha : logLo 41268363 1024 = (35911955411343/2048000000000 : Rat) := lo_bits (certified_bits _ _ 25905 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 41308664 1024 = (701486607819/40000000000 : Rat) := hi_bits (certified_bits _ _ 25907 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=614) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N614
