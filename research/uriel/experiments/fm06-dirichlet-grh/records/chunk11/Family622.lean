import SieveBridge
import C11Sum622
namespace FM06.C11.N622
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨622, (26151409/1048576 : Rat), (13075705/524288 : Rat), (65869776543909/10240000000000 : Rat), (32166361359/5000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (8788145189052079723679333202911245921272788457762388083796589744485640108033998491828430312368361101907262686258998114690069445687387746704809888577787246890100951976803509664813413328259626288260058817295057440852852045272019085669265204197044514131608538077121423825323486131/1809136701854665020772034564256094033219582937064811690249471207511039276776019696745013932733200956263354322805391736043979595497709636926464135338071009394541682445157867084000163244050939789099101359084655648053991077959579459937477411125079814005683287160346880000000000000 : Rat)⟩
def anchor := endpoints base 0 (112961329621/6400000000 : Rat)
theorem core_eq : coreData 622 = base := by
  unfold coreData; simp only [show 622<NP by decide,ite_true,Sum622.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1486600284222+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 45633028≤q) (hi : q<46260886) :
    sumDiv q (wList anchor) 0 ≤ 1486600284222 ∨ Ankeny.Checker.checkGen q 622=true := by
  apply Or.inl
  apply (divisor_bound anchor 97324769086 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b315 : blockOK 1024 45633028 45677591 = true := by
  have ha : logLo 45633028 1024 = (90296283177681/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26054 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45677591 1024 = (352746932479/20000000000 : Rat) := hi_bits (certified_bits _ _ 26055 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b316 : blockOK 1024 45677591 45722198 = true := by
  have ha : logLo 45677591 1024 = (36119899565433/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26055 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45722198 1024 = (1411096034163/80000000000 : Rat) := hi_bits (certified_bits _ _ 26057 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b317 : blockOK 1024 45722198 45766848 = true := by
  have ha : logLo 45722198 1024 = (180613360770771/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26057 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45766848 1024 = (2822300372573/160000000000 : Rat) := hi_bits (certified_bits _ _ 26058 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b318 : blockOK 1024 45766848 45811542 = true := by
  have ha : logLo 45766848 1024 = (90310146121287/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26058 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45811542 1024 = (141120433841/8000000000 : Rat) := hi_bits (certified_bits _ _ 26059 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b319 : blockOK 1024 45811542 45856279 = true := by
  have ha : logLo 45811542 1024 = (180627223714377/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26059 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45856279 1024 = (1411312642657/80000000000 : Rat) := hi_bits (certified_bits _ _ 26061 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b320 : blockOK 1024 45856279 45901060 = true := by
  have ha : logLo 45856279 1024 = (180641086657983/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26061 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45901060 1024 = (2822733589561/160000000000 : Rat) := hi_bits (certified_bits _ _ 26062 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b321 : blockOK 1024 45901060 45945885 = true := by
  have ha : logLo 45901060 1024 = (90324009064893/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26062 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45945885 1024 = (564590039611/32000000000 : Rat) := hi_bits (certified_bits _ _ 26064 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b322 : blockOK 1024 45945885 45990754 = true := by
  have ha : logLo 45945885 1024 = (11291367567087/640000000000 : Rat) := lo_bits (certified_bits _ _ 26064 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 45990754 1024 = (1411529251151/80000000000 : Rat) := hi_bits (certified_bits _ _ 26065 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b323 : blockOK 1024 45990754 46035666 = true := by
  have ha : logLo 45990754 1024 = (36133762509039/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26065 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46035666 1024 = (705818777699/40000000000 : Rat) := hi_bits (certified_bits _ _ 26067 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b324 : blockOK 1024 46035666 46080622 = true := by
  have ha : logLo 46035666 1024 = (180682675488801/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26067 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46080622 1024 = (2823383415043/160000000000 : Rat) := hi_bits (certified_bits _ _ 26068 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b325 : blockOK 1024 46080622 46125622 = true := by
  have ha : logLo 46080622 1024 = (45172401740151/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26068 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46125622 1024 = (2823600023537/160000000000 : Rat) := hi_bits (certified_bits _ _ 26070 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b326 : blockOK 1024 46125622 46170666 = true := by
  have ha : logLo 46125622 1024 = (18070346990421/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26070 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46170666 1024 = (352963540973/20000000000 : Rat) := hi_bits (certified_bits _ _ 26071 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b327 : blockOK 1024 46170666 46215754 = true := by
  have ha : logLo 46170666 1024 = (180710401376013/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26071 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46215754 1024 = (2823816632031/160000000000 : Rat) := hi_bits (certified_bits _ _ 26072 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b328 : blockOK 1024 46215754 46260886 = true := by
  have ha : logLo 46215754 1024 = (22589666605977/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26072 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46260886 1024 = (112961329621/6400000000 : Rat) := hi_bits (certified_bits _ _ 26074 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=622) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N622
