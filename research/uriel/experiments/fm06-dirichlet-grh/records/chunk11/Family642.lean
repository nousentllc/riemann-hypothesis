import SieveBridge
import C11Sum642
namespace FM06.C11.N642
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨642, (26568523/1048576 : Rat), (6642131/262144 : Rat), (1323911114373/204800000000 : Rat), (1034413863097/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (17888398458306634273163264818914558090693360198497803803589843198855383403064472967078576156999816046335449175244581241360043000173643368845266399239709080771521434191175496068742848331199805049461704448377711083071122381253327391907829946162487632701888366690093771443889850325137451/3658716654679291078083427961196133048551789650687707245834469343865987836584367313810762651932652619903975931497098004347222354852770572786419376421624596204098344201377238286663150137422638337183513129051648773120229126466945318701857129775860787253463624205163314502400000000000000 : Rat)⟩
def anchor := endpoints base 0 (286897950303/16000000000 : Rat)
theorem core_eq : coreData 642 = base := by
  unfold coreData; simp only [show 642<NP by decide,ite_true,Sum642.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1526054100895+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 60445477≤q) (hi : q<61277138) :
    sumDiv q (wList anchor) 0 ≤ 1526054100895 ∨ Ankeny.Checker.checkGen q 642=true := by
  apply Or.inl
  apply (divisor_bound anchor 98576681612 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b603 : blockOK 1024 60445477 60504505 = true := by
  have ha : logLo 60445477 1024 = (183469127153607/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26469 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60504505 1024 = (2866921722337/160000000000 : Rat) := hi_bits (certified_bits _ _ 26470 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b604 : blockOK 1024 60504505 60563591 = true := by
  have ha : logLo 60504505 1024 = (18347605862541/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26470 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60563591 1024 = (2867138330831/160000000000 : Rat) := hi_bits (certified_bits _ _ 26472 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b605 : blockOK 1024 60563591 60622735 = true := by
  have ha : logLo 60563591 1024 = (22936240196127/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26472 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60622735 1024 = (1433623317539/80000000000 : Rat) := hi_bits (certified_bits _ _ 26473 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b606 : blockOK 1024 60622735 60681936 = true := by
  have ha : logLo 60622735 1024 = (183496853040819/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26473 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60681936 1024 = (716865810893/40000000000 : Rat) := hi_bits (certified_bits _ _ 26475 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b607 : blockOK 1024 60681936 60741195 = true := by
  have ha : logLo 60681936 1024 = (7340428639377/409600000000 : Rat) := lo_bits (certified_bits _ _ 26475 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60741195 1024 = (2867571547819/160000000000 : Rat) := hi_bits (certified_bits _ _ 26476 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b608 : blockOK 1024 60741195 60800512 = true := by
  have ha : logLo 60741195 1024 = (45879411864057/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26476 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60800512 1024 = (2867788156313/160000000000 : Rat) := hi_bits (certified_bits _ _ 26478 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b609 : blockOK 1024 60800512 60859887 = true := by
  have ha : logLo 60800512 1024 = (91765755199917/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26478 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60859887 1024 = (35848705757/2000000000 : Rat) := hi_bits (certified_bits _ _ 26479 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b610 : blockOK 1024 60859887 60919320 = true := by
  have ha : logLo 60859887 1024 = (183538441871637/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26479 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60919320 1024 = (1434056534527/80000000000 : Rat) := hi_bits (certified_bits _ _ 26481 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b611 : blockOK 1024 60919320 60978811 = true := by
  have ha : logLo 60919320 1024 = (183552304815243/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26481 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 60978811 1024 = (2868221373301/160000000000 : Rat) := hi_bits (certified_bits _ _ 26482 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b612 : blockOK 1024 60978811 61038360 = true := by
  have ha : logLo 60978811 1024 = (91779618143523/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26482 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61038360 1024 = (717082419387/40000000000 : Rat) := hi_bits (certified_bits _ _ 26483 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b613 : blockOK 1024 61038360 61097967 = true := by
  have ha : logLo 61038360 1024 = (183566167758849/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26483 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61097967 1024 = (1434273143021/80000000000 : Rat) := hi_bits (certified_bits _ _ 26485 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b614 : blockOK 1024 61097967 61157632 = true := by
  have ha : logLo 61097967 1024 = (36716006140491/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26485 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61157632 1024 = (2868654590289/160000000000 : Rat) := hi_bits (certified_bits _ _ 26486 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b615 : blockOK 1024 61157632 61217356 = true := by
  have ha : logLo 61157632 1024 = (91793481087129/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26486 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61217356 1024 = (2868871198783/160000000000 : Rat) := hi_bits (certified_bits _ _ 26488 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b616 : blockOK 1024 61217356 61277138 = true := by
  have ha : logLo 61217356 1024 = (22950103139733/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26488 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61277138 1024 = (286897950303/16000000000 : Rat) := hi_bits (certified_bits _ _ 26489 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=642) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N642
