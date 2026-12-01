import SieveBridge
import C11Sum625
namespace FM06.C11.N625
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨625, (25/1 : Rat), (26214401/1048576 : Rat), (6591829684653/1024000000000 : Rat), (1030081693217/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (21992210331363639157546534256360731241709604238122437745303284896513300877380084705061878439556621696649289707769534157416619352215421037349202657436203368678139706102138710819346056672306150188019720762348146780606092809992795653313777993272449371109158163357296635259127741597/4522841754636662551930086410640235083048957342662029225623678018777598191940049241862534831833002390658385807013479340109948988744274092316160338345177523486354206112894667710000408110127349472747753397711639120134977694898948649843693527812699535014208217900867200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1415428204043/80000000000 : Rat)
theorem core_eq : coreData 625 = base := by
  unfold coreData; simp only [show 625<NP by decide,ite_true,Sum625.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1492509259781+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 47589064≤q) (hi : q<48290949) :
    sumDiv q (wList anchor) 0 ≤ 1492509259781 ∨ Ankeny.Checker.checkGen q 625=true := by
  apply Or.inl
  apply (divisor_bound anchor 97512067033 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b358 : blockOK 1024 47589064 47635537 = true := by
  have ha : logLo 47589064 1024 = (45255579401787/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26116 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47635537 1024 = (1414345161573/80000000000 : Rat) := hi_bits (certified_bits _ _ 26117 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b359 : blockOK 1024 47635537 47682056 = true := by
  have ha : logLo 47635537 1024 = (181029249078951/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26117 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47682056 1024 = (70722673291/4000000000 : Rat) := hi_bits (certified_bits _ _ 26119 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b360 : blockOK 1024 47682056 47728620 = true := by
  have ha : logLo 47682056 1024 = (181043112022557/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26119 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47728620 1024 = (2829015235887/160000000000 : Rat) := hi_bits (certified_bits _ _ 26120 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b361 : blockOK 1024 47728620 47775229 = true := by
  have ha : logLo 47728620 1024 = (4526251087359/256000000000 : Rat) := lo_bits (certified_bits _ _ 26120 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47775229 1024 = (1414561770067/80000000000 : Rat) := hi_bits (certified_bits _ _ 26121 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b362 : blockOK 1024 47775229 47821884 = true := by
  have ha : logLo 47775229 1024 = (181056974966163/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26121 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47821884 1024 = (707335037157/40000000000 : Rat) := hi_bits (certified_bits _ _ 26123 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b363 : blockOK 1024 47821884 47868585 = true := by
  have ha : logLo 47821884 1024 = (181070837909769/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26123 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47868585 1024 = (22635587623/1280000000 : Rat) := hi_bits (certified_bits _ _ 26124 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b364 : blockOK 1024 47868585 47915331 = true := by
  have ha : logLo 47868585 1024 = (45269442345393/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26124 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47915331 1024 = (2829665061369/160000000000 : Rat) := hi_bits (certified_bits _ _ 26126 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b365 : blockOK 1024 47915331 47962123 = true := by
  have ha : logLo 47915331 1024 = (90545816162589/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26126 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47962123 1024 = (176860835351/10000000000 : Rat) := hi_bits (certified_bits _ _ 26127 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b366 : blockOK 1024 47962123 48008961 = true := by
  have ha : logLo 47962123 1024 = (181098563796981/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26127 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48008961 1024 = (282998997411/16000000000 : Rat) := hi_bits (certified_bits _ _ 26129 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b367 : blockOK 1024 48008961 48055844 = true := by
  have ha : logLo 48008961 1024 = (181112426740587/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26129 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48055844 1024 = (2830098278357/160000000000 : Rat) := hi_bits (certified_bits _ _ 26130 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b368 : blockOK 1024 48055844 48102773 = true := by
  have ha : logLo 48055844 1024 = (18111935821239/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26130 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48102773 1024 = (2830314886851/160000000000 : Rat) := hi_bits (certified_bits _ _ 26132 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b369 : blockOK 1024 48102773 48149748 = true := by
  have ha : logLo 48102773 1024 = (45283305288999/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26132 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48149748 1024 = (1415211595549/80000000000 : Rat) := hi_bits (certified_bits _ _ 26133 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b370 : blockOK 1024 48149748 48196769 = true := by
  have ha : logLo 48149748 1024 = (181140152627799/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26133 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48196769 1024 = (566106299069/32000000000 : Rat) := hi_bits (certified_bits _ _ 26134 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b371 : blockOK 1024 48196769 48243836 = true := by
  have ha : logLo 48196769 1024 = (90573542049801/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26134 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48243836 1024 = (2830748103839/160000000000 : Rat) := hi_bits (certified_bits _ _ 26136 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b372 : blockOK 1024 48243836 48290949 = true := by
  have ha : logLo 48243836 1024 = (22645118380401/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26136 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48290949 1024 = (1415428204043/80000000000 : Rat) := hi_bits (certified_bits _ _ 26137 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=625) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N625
