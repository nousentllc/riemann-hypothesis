import SieveBridge
import C11Sum621
namespace FM06.C11.N621
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨621, (26130379/1048576 : Rat), (6532595/262144 : Rat), (65855913600303/10240000000000 : Rat), (514553477497/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4392606722361960430254306882649757660144738760972144958711780477764881204896287458777151102330468866715766810646807238323869549870200068294220702743554435881115470207394646897804417120942944889475602830607371502332359819146157963450533368149257758556670021979751460993725952253/904568350927332510386017282128047016609791468532405845124735603755519638388009848372506966366600478131677161402695868021989797748854818463232067669035504697270841222578933542000081622025469894549550679542327824026995538979789729968738705562539907002841643580173440000000000000 : Rat)⟩
def anchor := endpoints base 0 (564373431117/32000000000 : Rat)
theorem core_eq : coreData 621 = base := by
  unfold coreData; simp only [show 621<NP by decide,ite_true,Sum621.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1484509424095+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 44969777≤q) (hi : q<45633028) :
    sumDiv q (wList anchor) 0 ≤ 1484509424095 ∨ Ankeny.Checker.checkGen q 621=true := by
  apply Or.inl
  apply (divisor_bound anchor 97267294849 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b300 : blockOK 1024 44969777 45013692 = true := by
  have ha : logLo 44969777 1024 = (11277504623481/640000000000 : Rat) := lo_bits (certified_bits _ _ 26032 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45013692 1024 = (563940214129/32000000000 : Rat) := hi_bits (certified_bits _ _ 26034 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b301 : blockOK 1024 45013692 45057650 = true := by
  have ha : logLo 45013692 1024 = (90226968459651/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26034 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45057650 1024 = (704952343723/40000000000 : Rat) := hi_bits (certified_bits _ _ 26035 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b302 : blockOK 1024 45057650 45101651 = true := by
  have ha : logLo 45057650 1024 = (36092173678221/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26035 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45101651 1024 = (2819917679139/160000000000 : Rat) := hi_bits (certified_bits _ _ 26036 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b303 : blockOK 1024 45101651 45145695 = true := by
  have ha : logLo 45101651 1024 = (45116949965727/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26036 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45145695 1024 = (2820134287633/160000000000 : Rat) := hi_bits (certified_bits _ _ 26038 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b304 : blockOK 1024 45145695 45189782 = true := by
  have ha : logLo 45145695 1024 = (90240831403257/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26038 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45189782 1024 = (70506064797/4000000000 : Rat) := hi_bits (certified_bits _ _ 26039 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b305 : blockOK 1024 45189782 45233912 = true := by
  have ha : logLo 45189782 1024 = (180488594278317/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26039 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45233912 1024 = (1410229600187/80000000000 : Rat) := hi_bits (certified_bits _ _ 26041 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b306 : blockOK 1024 45233912 45278085 = true := by
  have ha : logLo 45233912 1024 = (180502457221923/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26041 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45278085 1024 = (2820567504621/160000000000 : Rat) := hi_bits (certified_bits _ _ 26042 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b307 : blockOK 1024 45278085 45322301 = true := by
  have ha : logLo 45278085 1024 = (90254694346863/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26042 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45322301 1024 = (564156822623/32000000000 : Rat) := hi_bits (certified_bits _ _ 26044 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b308 : blockOK 1024 45322301 45366561 = true := by
  have ha : logLo 45322301 1024 = (45130812909333/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26044 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45366561 1024 = (1410446208681/80000000000 : Rat) := hi_bits (certified_bits _ _ 26045 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b309 : blockOK 1024 45366561 45410864 = true := by
  have ha : logLo 45366561 1024 = (36106036621827/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26045 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45410864 1024 = (44079828529/2500000000 : Rat) := hi_bits (certified_bits _ _ 26047 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b310 : blockOK 1024 45410864 45455210 = true := by
  have ha : logLo 45410864 1024 = (180544046052741/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26047 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45455210 1024 = (2821217330103/160000000000 : Rat) := hi_bits (certified_bits _ _ 26048 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b311 : blockOK 1024 45455210 45499599 = true := by
  have ha : logLo 45455210 1024 = (2821109023821/160000000000 : Rat) := lo_bits (certified_bits _ _ 26048 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45499599 1024 = (56426512687/3200000000 : Rat) := hi_bits (certified_bits _ _ 26049 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b312 : blockOK 1024 45499599 45544032 = true := by
  have ha : logLo 45499599 1024 = (180557908996347/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26049 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45544032 1024 = (705385560711/40000000000 : Rat) := hi_bits (certified_bits _ _ 26051 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b313 : blockOK 1024 45544032 45588508 = true := by
  have ha : logLo 45544032 1024 = (180571771939953/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26051 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45588508 1024 = (2821650547091/160000000000 : Rat) := hi_bits (certified_bits _ _ 26052 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b314 : blockOK 1024 45588508 45633028 = true := by
  have ha : logLo 45588508 1024 = (45144675852939/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26052 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45633028 1024 = (564373431117/32000000000 : Rat) := hi_bits (certified_bits _ _ 26054 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=621) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N621
