import SieveBridge
import C11Sum641
namespace FM06.C11.N641
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨641, (26547823/1048576 : Rat), (1659239/65536 : Rat), (66174761303241/10240000000000 : Rat), (258522237589/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (8941352144357029061584783685820544276219310344441775687663031803338300760880541428205011659753049748720753642881644439166632306081263241873618094443144988640163070275948192027271598913516100513939122172959188919217213725438898859255708825714028050405333571631028594024515270780879663/1829358327339645539041713980598066524275894825343853622917234671932993918292183656905381325966326309951987965748549002173611177426385286393209688210812298102049172100688619143331575068711319168591756564525824386560114563233472659350928564887930393626731812102581657251200000000000000 : Rat)⟩
def anchor := endpoints base 0 (286681341809/16000000000 : Rat)
theorem core_eq : coreData 641 = base := by
  unfold coreData; simp only [show 641<NP by decide,ite_true,Sum641.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1524054090862+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 59625102≤q) (hi : q<60445477) :
    sumDiv q (wList anchor) 0 ≤ 1524054090862 ∨ Ankeny.Checker.checkGen q 641=true := by
  apply Or.inl
  apply (divisor_bound anchor 98504412311 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b589 : blockOK 1024 59625102 59683329 = true := by
  have ha : logLo 59625102 1024 = (183330497717547/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26449 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59683329 1024 = (2864755637397/160000000000 : Rat) := hi_bits (certified_bits _ _ 26450 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b590 : blockOK 1024 59683329 59741613 = true := by
  have ha : logLo 59683329 1024 = (3666748583787/204800000000 : Rat) := lo_bits (certified_bits _ _ 26450 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59741613 1024 = (2864972245891/160000000000 : Rat) := hi_bits (certified_bits _ _ 26452 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b591 : blockOK 1024 59741613 59799954 = true := by
  have ha : logLo 59741613 1024 = (45837823033239/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26452 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59799954 1024 = (1432540275069/80000000000 : Rat) := hi_bits (certified_bits _ _ 26453 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b592 : blockOK 1024 59799954 59858352 = true := by
  have ha : logLo 59799954 1024 = (183358223604759/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26453 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59858352 1024 = (358162144829/20000000000 : Rat) := hi_bits (certified_bits _ _ 26455 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b593 : blockOK 1024 59858352 59916807 = true := by
  have ha : logLo 59858352 1024 = (36674417309673/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26455 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59916807 1024 = (2865405462879/160000000000 : Rat) := hi_bits (certified_bits _ _ 26456 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b594 : blockOK 1024 59916807 59975319 = true := by
  have ha : logLo 59916807 1024 = (22922377252521/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26456 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59975319 1024 = (1432756883563/80000000000 : Rat) := hi_bits (certified_bits _ _ 26457 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b595 : blockOK 1024 59975319 60033888 = true := by
  have ha : logLo 59975319 1024 = (183385949491971/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26457 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60033888 1024 = (143286518781/8000000000 : Rat) := hi_bits (certified_bits _ _ 26459 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b596 : blockOK 1024 60033888 60092514 = true := by
  have ha : logLo 60033888 1024 = (183399812435577/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26459 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60092514 1024 = (2865838679867/160000000000 : Rat) := hi_bits (certified_bits _ _ 26460 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b597 : blockOK 1024 60092514 60151198 = true := by
  have ha : logLo 60092514 1024 = (9170337195369/512000000000 : Rat) := lo_bits (certified_bits _ _ 26460 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60151198 1024 = (2866055288361/160000000000 : Rat) := hi_bits (certified_bits _ _ 26462 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b598 : blockOK 1024 60151198 60209939 = true := by
  have ha : logLo 60151198 1024 = (91710303425493/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26462 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60209939 1024 = (89567612269/5000000000 : Rat) := hi_bits (certified_bits _ _ 26463 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b599 : blockOK 1024 60209939 60268737 = true := by
  have ha : logLo 60209939 1024 = (183427538322789/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26463 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60268737 1024 = (1433190100551/80000000000 : Rat) := hi_bits (certified_bits _ _ 26465 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b600 : blockOK 1024 60268737 60327593 = true := by
  have ha : logLo 60268737 1024 = (36688280253279/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26465 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60327593 1024 = (2866488505349/160000000000 : Rat) := hi_bits (certified_bits _ _ 26466 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b601 : blockOK 1024 60327593 60386506 = true := by
  have ha : logLo 60327593 1024 = (91724166369099/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26466 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60386506 1024 = (2866705113843/160000000000 : Rat) := hi_bits (certified_bits _ _ 26468 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b602 : blockOK 1024 60386506 60445477 = true := by
  have ha : logLo 60386506 1024 = (45865548920451/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26468 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60445477 1024 = (286681341809/16000000000 : Rat) := hi_bits (certified_bits _ _ 26469 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=641) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N641
