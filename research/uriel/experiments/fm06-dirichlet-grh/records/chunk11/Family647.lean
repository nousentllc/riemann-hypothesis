import SieveBridge
import C11Sum647
namespace FM06.C11.N647
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨647, (26671783/1048576 : Rat), (3333973/131072 : Rat), (66271801908483/10240000000000 : Rat), (517802604907/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3726889335359561633903980322632077323420591914936504947844750963177331850654774609676511791323599716251315145390360374949728675784918621519170266699274240008787873383682767414103433006359847521154121315039234883945495061119974618009143020379180546190533025868378052417641135386050576707173/761051480698166676797672891922388233495782041134375328059650885452236062881832537129433644609837037792535985498677104433267895644102233230589487699150343068712598626500580024627945191660351711836711157730597987121125420710952529215832652493241690286986595202728123631301475200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2880134840471/160000000000 : Rat)
theorem core_eq : coreData 647 = base := by
  unfold coreData; simp only [show 647<NP by decide,ite_true,Sum647.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1535891716452+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 64846268≤q) (hi : q<65674348) :
    sumDiv q (wList anchor) 0 ≤ 1535891716452 ∨ Ankeny.Checker.checkGen q 647=true := by
  apply Or.inl
  apply (divisor_bound anchor 98877759907 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b675 : blockOK 1024 64846268 64909594 = true := by
  have ha : logLo 64846268 1024 = (184190000221119/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26573 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64909594 1024 = (115127414561/6400000000 : Rat) := hi_bits (certified_bits _ _ 26574 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b676 : blockOK 1024 64909594 64972982 = true := by
  have ha : logLo 64909594 1024 = (92098465846461/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26574 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64972982 1024 = (2878401972519/160000000000 : Rat) := hi_bits (certified_bits _ _ 26576 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b677 : blockOK 1024 64972982 65036432 = true := by
  have ha : logLo 64972982 1024 = (11513174664783/640000000000 : Rat) := lo_bits (certified_bits _ _ 26576 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65036432 1024 = (1439255138383/80000000000 : Rat) := hi_bits (certified_bits _ _ 26577 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b678 : blockOK 1024 65036432 65099944 = true := by
  have ha : logLo 65036432 1024 = (184217726108331/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26577 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65099944 1024 = (143936344263/8000000000 : Rat) := hi_bits (certified_bits _ _ 26579 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b679 : blockOK 1024 65099944 65163518 = true := by
  have ha : logLo 65099944 1024 = (184231589051937/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26579 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65163518 1024 = (2878835189507/160000000000 : Rat) := hi_bits (certified_bits _ _ 26580 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b680 : blockOK 1024 65163518 65227154 = true := by
  have ha : logLo 65163518 1024 = (9211926026187/512000000000 : Rat) := lo_bits (certified_bits _ _ 26580 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65227154 1024 = (1439471746877/80000000000 : Rat) := hi_bits (certified_bits _ _ 26581 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b681 : blockOK 1024 65227154 65290852 = true := by
  have ha : logLo 65227154 1024 = (184245451995543/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26581 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65290852 1024 = (359895012781/20000000000 : Rat) := hi_bits (certified_bits _ _ 26583 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b682 : blockOK 1024 65290852 65354612 = true := by
  have ha : logLo 65290852 1024 = (184259314939149/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26583 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65354612 1024 = (575853681299/32000000000 : Rat) := hi_bits (certified_bits _ _ 26584 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b683 : blockOK 1024 65354612 65418434 = true := by
  have ha : logLo 65354612 1024 = (23033280801369/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26584 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65418434 1024 = (2879485014989/160000000000 : Rat) := hi_bits (certified_bits _ _ 26586 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b684 : blockOK 1024 65418434 65482319 = true := by
  have ha : logLo 65418434 1024 = (92140054677279/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26586 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65482319 1024 = (719898329809/40000000000 : Rat) := hi_bits (certified_bits _ _ 26587 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b685 : blockOK 1024 65482319 65546266 = true := by
  have ha : logLo 65482319 1024 = (184287040826361/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26587 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65546266 1024 = (287980992773/16000000000 : Rat) := hi_bits (certified_bits _ _ 26589 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b686 : blockOK 1024 65546266 65610276 = true := by
  have ha : logLo 65546266 1024 = (184300903769967/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26589 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65610276 1024 = (2879918231977/160000000000 : Rat) := hi_bits (certified_bits _ _ 26590 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b687 : blockOK 1024 65610276 65674348 = true := by
  have ha : logLo 65610276 1024 = (18430783524177/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26590 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65674348 1024 = (2880134840471/160000000000 : Rat) := hi_bits (certified_bits _ _ 26592 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=647) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N647
