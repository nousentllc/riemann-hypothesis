import SieveBridge
import C11Sum634
namespace FM06.C11.N634
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨634, (26402469/1048576 : Rat), (13201235/524288 : Rat), (66063857754393/10240000000000 : Rat), (258089020601/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (55671605013137382711245143080065924894522769552136432332611439251694462267727999112644431037929218119529840666927320812935384791574034997196462522640043011677149545995372568384708132664489904216484022947790845087592423482461004914535160952414721087237168470645597086245880102454447/11415652588702936281071538100455953349615568332878961765474163319394657836456684286461037915546498034021765776902021854437511247590547809005988693983228069279558016228946141300041030069961430069215329575824177139220683701924946392205482464199253626375861541981788812800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1425608803261/80000000000 : Rat)
theorem core_eq : coreData 634 = base := by
  unfold coreData; simp only [show 634<NP by decide,ite_true,Sum634.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1510199127249+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 54027481≤q) (hi : q<54824323) :
    sumDiv q (wList anchor) 0 ≤ 1510199127249 ∨ Ankeny.Checker.checkGen q 634=true := by
  apply Or.inl
  apply (divisor_bound anchor 98073396966 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b488 : blockOK 1024 54027481 54080242 = true := by
  have ha : logLo 54027481 1024 = (182318502834309/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26303 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54080242 1024 = (1424525760791/80000000000 : Rat) := hi_bits (certified_bits _ _ 26305 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b489 : blockOK 1024 54080242 54133054 = true := by
  have ha : logLo 54080242 1024 = (36466473155583/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26305 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54133054 1024 = (2849159825829/160000000000 : Rat) := hi_bits (certified_bits _ _ 26306 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b490 : blockOK 1024 54133054 54185918 = true := by
  have ha : logLo 54133054 1024 = (91169648624859/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26306 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54185918 1024 = (2849376434323/160000000000 : Rat) := hi_bits (certified_bits _ _ 26308 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b491 : blockOK 1024 54185918 54238833 = true := by
  have ha : logLo 54185918 1024 = (45588290048331/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26308 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54238833 1024 = (284948473857/16000000000 : Rat) := hi_bits (certified_bits _ _ 26309 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b492 : blockOK 1024 54238833 54291800 = true := by
  have ha : logLo 54238833 1024 = (182360091665127/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26309 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54291800 1024 = (2849593042817/160000000000 : Rat) := hi_bits (certified_bits _ _ 26310 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b493 : blockOK 1024 54291800 54344819 = true := by
  have ha : logLo 54291800 1024 = (18236702313693/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26310 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54344819 1024 = (2849809651311/160000000000 : Rat) := hi_bits (certified_bits _ _ 26312 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b494 : blockOK 1024 54344819 54397890 = true := by
  have ha : logLo 54344819 1024 = (22797610760067/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26312 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54397890 1024 = (1424958977779/80000000000 : Rat) := hi_bits (certified_bits _ _ 26313 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b495 : blockOK 1024 54397890 54451012 = true := by
  have ha : logLo 54397890 1024 = (182387817552339/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26313 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54451012 1024 = (712533641013/40000000000 : Rat) := hi_bits (certified_bits _ _ 26315 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b496 : blockOK 1024 54451012 54504186 = true := by
  have ha : logLo 54451012 1024 = (36480336099189/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26315 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54504186 1024 = (2850242868299/160000000000 : Rat) := hi_bits (certified_bits _ _ 26316 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b497 : blockOK 1024 54504186 54557412 = true := by
  have ha : logLo 54504186 1024 = (45602152991937/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26316 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54557412 1024 = (2850459476793/160000000000 : Rat) := hi_bits (certified_bits _ _ 26318 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b498 : blockOK 1024 54557412 54610690 = true := by
  have ha : logLo 54557412 1024 = (91211237455677/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26318 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54610690 1024 = (35632097263/2000000000 : Rat) := hi_bits (certified_bits _ _ 26319 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b499 : blockOK 1024 54610690 54664020 = true := by
  have ha : logLo 54610690 1024 = (182429406383157/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26319 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54664020 1024 = (2850676085287/160000000000 : Rat) := hi_bits (certified_bits _ _ 26320 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b500 : blockOK 1024 54664020 54717402 = true := by
  have ha : logLo 54664020 1024 = (2280454223187/128000000000 : Rat) := lo_bits (certified_bits _ _ 26320 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54717402 1024 = (2850892693781/160000000000 : Rat) := hi_bits (certified_bits _ _ 26322 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b501 : blockOK 1024 54717402 54770836 = true := by
  have ha : logLo 54717402 1024 = (91225100399283/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26322 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54770836 1024 = (712750249507/40000000000 : Rat) := hi_bits (certified_bits _ _ 26323 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b502 : blockOK 1024 54770836 54824323 = true := by
  have ha : logLo 54770836 1024 = (182457132270369/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26323 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 54824323 1024 = (1425608803261/80000000000 : Rat) := hi_bits (certified_bits _ _ 26325 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=634) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N634
