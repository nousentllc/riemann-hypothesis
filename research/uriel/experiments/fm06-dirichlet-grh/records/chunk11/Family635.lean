import SieveBridge
import C11Sum635
namespace FM06.C11.N635
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨635, (13211641/524288 : Rat), (26423283/1048576 : Rat), (33042326084901/5120000000000 : Rat), (206536199029/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1740299451964304837457224824380293555987358385504036075252432804603479594417600353890041214196393030944702815442337641514853297043536853886598817589252696646376048608479963570335462122537851502357014285610469139412756143342500408688938326531508093486160877030792784675037886620221/356739143396966758783485565639248542175486510402467555171067603731083057389271383951907434860828063563180180528188182951172226487204619031437146686975877164986188007154566915626282189686294689662979049244505535600646365685154574756421327006226675824245673186930900400000000000000 : Rat)⟩
def anchor := endpoints base 0 (1426691845731/80000000000 : Rat)
theorem core_eq : coreData 635 = base := by
  unfold coreData; simp only [show 635<NP by decide,ite_true,Sum635.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1512215106314+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 54824323≤q) (hi : q<55578644) :
    sumDiv q (wList anchor) 0 ≤ 1512215106314 ∨ Ankeny.Checker.checkGen q 635=true := by
  apply Or.inl
  apply (divisor_bound anchor 98145714876 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b503 : blockOK 1024 54824323 54877862 = true := by
  have ha : logLo 54824323 1024 = (7298839808559/409600000000 : Rat) := lo_bits (certified_bits _ _ 26325 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54877862 1024 = (2851325910769/160000000000 : Rat) := hi_bits (certified_bits _ _ 26326 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b504 : blockOK 1024 54877862 54931453 = true := by
  have ha : logLo 54877862 1024 = (91238963342889/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26326 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54931453 1024 = (2851542519263/160000000000 : Rat) := hi_bits (certified_bits _ _ 26328 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b505 : blockOK 1024 54931453 54985096 = true := by
  have ha : logLo 54931453 1024 = (22811473703673/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26328 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54985096 1024 = (285165082351/16000000000 : Rat) := hi_bits (certified_bits _ _ 26329 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b506 : blockOK 1024 54985096 55038792 = true := by
  have ha : logLo 54985096 1024 = (182498721101187/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26329 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55038792 1024 = (712966858001/40000000000 : Rat) := hi_bits (certified_bits _ _ 26331 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b507 : blockOK 1024 55038792 55092540 = true := by
  have ha : logLo 55038792 1024 = (182512584044793/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26331 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55092540 1024 = (2851975736251/160000000000 : Rat) := hi_bits (certified_bits _ _ 26332 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b508 : blockOK 1024 55092540 55146341 = true := by
  have ha : logLo 55092540 1024 = (45629878879149/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26332 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55146341 1024 = (1426042020249/80000000000 : Rat) := hi_bits (certified_bits _ _ 26333 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b509 : blockOK 1024 55146341 55200194 = true := by
  have ha : logLo 55146341 1024 = (182526446988399/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26333 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55200194 1024 = (89134395281/5000000000 : Rat) := hi_bits (certified_bits _ _ 26335 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b510 : blockOK 1024 55200194 55254100 = true := by
  have ha : logLo 55200194 1024 = (36508061986401/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26335 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55254100 1024 = (2852408953239/160000000000 : Rat) := hi_bits (certified_bits _ _ 26336 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b511 : blockOK 1024 55254100 55308059 = true := by
  have ha : logLo 55254100 1024 = (5704601293869/320000000000 : Rat) := lo_bits (certified_bits _ _ 26336 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55308059 1024 = (2852625561733/160000000000 : Rat) := hi_bits (certified_bits _ _ 26338 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b512 : blockOK 1024 55308059 55362070 = true := by
  have ha : logLo 55308059 1024 = (91280552173707/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26338 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55362070 1024 = (142636693299/8000000000 : Rat) := hi_bits (certified_bits _ _ 26339 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b513 : blockOK 1024 55362070 55416134 = true := by
  have ha : logLo 55362070 1024 = (182568035819217/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26339 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55416134 1024 = (1426475237237/80000000000 : Rat) := hi_bits (certified_bits _ _ 26341 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b514 : blockOK 1024 55416134 55470251 = true := by
  have ha : logLo 55416134 1024 = (182581898762823/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26341 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55470251 1024 = (2853058778721/160000000000 : Rat) := hi_bits (certified_bits _ _ 26342 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b515 : blockOK 1024 55470251 55524421 = true := by
  have ha : logLo 55470251 1024 = (91294415117313/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26342 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55524421 1024 = (570655077443/32000000000 : Rat) := hi_bits (certified_bits _ _ 26344 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b516 : blockOK 1024 55524421 55578644 = true := by
  have ha : logLo 55524421 1024 = (22825336647279/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26344 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55578644 1024 = (1426691845731/80000000000 : Rat) := hi_bits (certified_bits _ _ 26345 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=635) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N635
