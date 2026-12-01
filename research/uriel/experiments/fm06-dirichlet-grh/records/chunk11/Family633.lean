import SieveBridge
import C11Sum633
namespace FM06.C11.N633
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨633, (13190819/524288 : Rat), (26381639/1048576 : Rat), (66049994810787/10240000000000 : Rat), (103213947391/16000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13913392690657001177222761846017388510502270694576217673231386406637390520108003034671208958777070373920804405954005495742594360107111968984765602406777149665191278277179919811450759039733039501819593528512661397393360246066724299791215360403484154414668483219947757015405258210643/2853913147175734070267884525113988337403892083219740441368540829848664459114171071615259478886624508505441444225505463609377811897636952251497173495807017319889504057236535325010257517490357517303832393956044284805170925481236598051370616049813406593965385495447203200000000000000 : Rat)⟩
def anchor := endpoints base 0 (44513045517/2500000000 : Rat)
theorem core_eq : coreData 633 = base := by
  unfold coreData; simp only [show 633<NP by decide,ite_true,Sum633.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1508341633820+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 53294215≤q) (hi : q<54027481) :
    sumDiv q (wList anchor) 0 ≤ 1508341633820 ∨ Ankeny.Checker.checkGen q 633=true := by
  apply Or.inl
  apply (divisor_bound anchor 98016063827 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b474 : blockOK 1024 53294215 53346260 = true := by
  have ha : logLo 53294215 1024 = (182179873398249/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26283 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53346260 1024 = (569355426479/32000000000 : Rat) := hi_bits (certified_bits _ _ 26284 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b475 : blockOK 1024 53346260 53398355 = true := by
  have ha : logLo 53346260 1024 = (45546701217513/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26284 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53398355 1024 = (2846993740889/160000000000 : Rat) := hi_bits (certified_bits _ _ 26286 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b476 : blockOK 1024 53398355 53450501 = true := by
  have ha : logLo 53398355 1024 = (91100333906829/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26286 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53450501 1024 = (177943877821/10000000000 : Rat) := hi_bits (certified_bits _ _ 26287 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b477 : blockOK 1024 53450501 53502698 = true := by
  have ha : logLo 53450501 1024 = (182207599285461/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26287 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53502698 1024 = (284731865363/16000000000 : Rat) := hi_bits (certified_bits _ _ 26289 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b478 : blockOK 1024 53502698 53554946 = true := by
  have ha : logLo 53502698 1024 = (182221462229067/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26289 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53554946 1024 = (2847426957877/160000000000 : Rat) := hi_bits (certified_bits _ _ 26290 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b479 : blockOK 1024 53554946 53607245 = true := by
  have ha : logLo 53554946 1024 = (18222839370087/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26290 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53607245 1024 = (2847643566371/160000000000 : Rat) := hi_bits (certified_bits _ _ 26292 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b480 : blockOK 1024 53607245 53659595 = true := by
  have ha : logLo 53607245 1024 = (45560564161119/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26292 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53659595 1024 = (1423875935309/80000000000 : Rat) := hi_bits (certified_bits _ _ 26293 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b481 : blockOK 1024 53659595 53711996 = true := by
  have ha : logLo 53659595 1024 = (182249188116279/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26293 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53711996 1024 = (355996059889/20000000000 : Rat) := hi_bits (certified_bits _ _ 26295 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b482 : blockOK 1024 53711996 53764449 = true := by
  have ha : logLo 53711996 1024 = (36452610211977/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26295 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53764449 1024 = (2848076783359/160000000000 : Rat) := hi_bits (certified_bits _ _ 26296 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b483 : blockOK 1024 53764449 53816953 = true := by
  have ha : logLo 53764449 1024 = (22783747816461/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26296 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53816953 1024 = (1424092543803/80000000000 : Rat) := hi_bits (certified_bits _ _ 26297 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b484 : blockOK 1024 53816953 53869508 = true := by
  have ha : logLo 53816953 1024 = (182276914003491/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26297 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53869508 1024 = (28484016961/1600000000 : Rat) := hi_bits (certified_bits _ _ 26299 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b485 : blockOK 1024 53869508 53922114 = true := by
  have ha : logLo 53869508 1024 = (182290776947097/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26299 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53922114 1024 = (2848510000347/160000000000 : Rat) := hi_bits (certified_bits _ _ 26300 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b486 : blockOK 1024 53922114 53974772 = true := by
  have ha : logLo 53922114 1024 = (1822977084189/102400000000 : Rat) := lo_bits (certified_bits _ _ 26300 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53974772 1024 = (2848726608841/160000000000 : Rat) := hi_bits (certified_bits _ _ 26302 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b487 : blockOK 1024 53974772 54027481 = true := by
  have ha : logLo 53974772 1024 = (91155785681253/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26302 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54027481 1024 = (44513045517/2500000000 : Rat) := hi_bits (certified_bits _ _ 26303 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=633) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N633
