import SieveBridge
import C11Sum643
namespace FM06.C11.N643
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨643, (26589207/1048576 : Rat), (3323651/131072 : Rat), (4138088666391/640000000000 : Rat), (1034630471591/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5752945085700003574894969671132177413168559316648411826112675947725305357042964589385033418892177012817355285419887071447336297913389304757671829773837292136972232703851877386651813725066454412319436942991650418113426570758302016821917468153625079884793511999550872497262995338194379559/1176277404479392081603822089524556775109400372696097879535781894052915089461874091390160192596347817299128261976317008397631987085165739150833829519552307679617617660742782109162202769181378225404499470990105080558153664159122919962647067222939243101988555181960005612521600000000000000 : Rat)⟩
def anchor := endpoints base 0 (179460137279/10000000000 : Rat)
theorem core_eq : coreData 643 = base := by
  unfold coreData; simp only [show 643<NP by decide,ite_true,Sum643.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1527889019991+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 61277138≤q) (hi : q<62180906) :
    sumDiv q (wList anchor) 0 ≤ 1527889019991 ∨ Ankeny.Checker.checkGen q 643=true := by
  apply Or.inl
  apply (divisor_bound anchor 98633911501 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b617 : blockOK 1024 61277138 61336978 = true := by
  have ha : logLo 61277138 1024 = (183607756589667/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26489 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61336978 1024 = (717299027881/40000000000 : Rat) := hi_bits (certified_bits _ _ 26491 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b618 : blockOK 1024 61336978 61396877 = true := by
  have ha : logLo 61336978 1024 = (183621619533273/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26491 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61396877 1024 = (2869304415771/160000000000 : Rat) := hi_bits (certified_bits _ _ 26492 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b619 : blockOK 1024 61396877 61456834 = true := by
  have ha : logLo 61396877 1024 = (45907137751269/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26492 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61456834 1024 = (573904204853/32000000000 : Rat) := hi_bits (certified_bits _ _ 26494 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b620 : blockOK 1024 61456834 61516850 = true := by
  have ha : logLo 61456834 1024 = (91821206974341/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26494 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61516850 1024 = (22418979129/1250000000 : Rat) := hi_bits (certified_bits _ _ 26495 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b621 : blockOK 1024 61516850 61576925 = true := by
  have ha : logLo 61516850 1024 = (36729869084097/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26495 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61576925 1024 = (2869737632759/160000000000 : Rat) := hi_bits (certified_bits _ _ 26496 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b622 : blockOK 1024 61576925 61637058 = true := by
  have ha : logLo 61576925 1024 = (1434814663221/80000000000 : Rat) := lo_bits (certified_bits _ _ 26496 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61637058 1024 = (2869954241253/160000000000 : Rat) := hi_bits (certified_bits _ _ 26498 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b623 : blockOK 1024 61637058 61697250 = true := by
  have ha : logLo 61637058 1024 = (91835069917947/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26498 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61697250 1024 = (5740125091/320000000 : Rat) := hi_bits (certified_bits _ _ 26499 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b624 : blockOK 1024 61697250 61757501 = true := by
  have ha : logLo 61697250 1024 = (183677071307697/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26499 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61757501 1024 = (1435139576997/80000000000 : Rat) := hi_bits (certified_bits _ _ 26501 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b625 : blockOK 1024 61757501 61817811 = true := by
  have ha : logLo 61757501 1024 = (183690934251303/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26501 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61817811 1024 = (2870387458241/160000000000 : Rat) := hi_bits (certified_bits _ _ 26502 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b626 : blockOK 1024 61817811 61878179 = true := by
  have ha : logLo 61817811 1024 = (91848932861553/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26502 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61878179 1024 = (574120813347/32000000000 : Rat) := hi_bits (certified_bits _ _ 26504 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b627 : blockOK 1024 61878179 61938606 = true := by
  have ha : logLo 61878179 1024 = (22963966083339/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26504 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61938606 1024 = (1435356185491/80000000000 : Rat) := hi_bits (certified_bits _ _ 26505 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b628 : blockOK 1024 61938606 61999092 = true := by
  have ha : logLo 61938606 1024 = (36743732027703/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26505 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 61999092 1024 = (717732244869/40000000000 : Rat) := hi_bits (certified_bits _ _ 26507 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b629 : blockOK 1024 61999092 62059637 = true := by
  have ha : logLo 61999092 1024 = (183732523082121/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26507 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62059637 1024 = (2871037283723/160000000000 : Rat) := hi_bits (certified_bits _ _ 26508 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b630 : blockOK 1024 62059637 62120242 = true := by
  have ha : logLo 62059637 1024 = (45934863638481/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26508 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62120242 1024 = (287114558797/16000000000 : Rat) := hi_bits (certified_bits _ _ 26509 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b631 : blockOK 1024 62120242 62180906 = true := by
  have ha : logLo 62120242 1024 = (183746386025727/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26509 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62180906 1024 = (179460137279/10000000000 : Rat) := hi_bits (certified_bits _ _ 26511 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=643) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N643
