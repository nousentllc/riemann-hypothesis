import SieveBridge
import C11Sum632
namespace FM06.C11.N632
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨632, (26360791/1048576 : Rat), (3295099/131072 : Rat), (66036131867181/10240000000000 : Rat), (128990358177/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (222541917766822489383080033389052272367443436084047267078279039731882636177768202089610334741771899276917940056450395158477619504585296346305669438190710231020353297687170288413175238404566536480781968857523553992825188596212751508401408488938674611693141700231056258519773687484663/45662610354811745124286152401823813398462273331515847061896653277578631345826737145844151662185992136087063107608087417750044990362191236023954775932912277118232064915784565200164120279845720276861318303296708556882734807699785568821929856797014505503446167927155251200000000000000 : Rat)⟩
def anchor := endpoints base 0 (711667207037/40000000000 : Rat)
theorem core_eq : coreData 632 = base := by
  unfold coreData; simp only [show 632<NP by decide,ite_true,Sum632.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1506277408988+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 52570900≤q) (hi : q<53294215) :
    sumDiv q (wList anchor) 0 ≤ 1506277408988 ∨ Ankeny.Checker.checkGen q 632=true := by
  apply Or.inl
  apply (divisor_bound anchor 97958718369 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b460 : blockOK 1024 52570900 52622238 = true := by
  have ha : logLo 52570900 1024 = (182041243962189/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26263 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52622238 1024 = (568922209491/32000000000 : Rat) := hi_bits (certified_bits _ _ 26264 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b461 : blockOK 1024 52622238 52673626 = true := by
  have ha : logLo 52622238 1024 = (22756021929249/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26264 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52673626 1024 = (2844827655949/160000000000 : Rat) := hi_bits (certified_bits _ _ 26266 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b462 : blockOK 1024 52673626 52725065 = true := by
  have ha : logLo 52673626 1024 = (91031019188799/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26266 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52725065 1024 = (711233990049/40000000000 : Rat) := hi_bits (certified_bits _ _ 26267 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b463 : blockOK 1024 52725065 52776554 = true := by
  have ha : logLo 52725065 1024 = (182068969849401/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26267 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52776554 1024 = (284515256869/16000000000 : Rat) := hi_bits (certified_bits _ _ 26269 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b464 : blockOK 1024 52776554 52828093 = true := by
  have ha : logLo 52776554 1024 = (182082832793007/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26269 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52828093 1024 = (2845260872937/160000000000 : Rat) := hi_bits (certified_bits _ _ 26270 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b465 : blockOK 1024 52828093 52879682 = true := by
  have ha : logLo 52828093 1024 = (18208976426481/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26270 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52879682 1024 = (88917786787/5000000000 : Rat) := hi_bits (certified_bits _ _ 26271 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b466 : blockOK 1024 52879682 52931322 = true := by
  have ha : logLo 52879682 1024 = (182096695736613/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26271 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52931322 1024 = (1422792892839/80000000000 : Rat) := hi_bits (certified_bits _ _ 26273 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b467 : blockOK 1024 52931322 52983012 = true := by
  have ha : logLo 52931322 1024 = (182110558680219/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26273 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52983012 1024 = (113827763597/6400000000 : Rat) := hi_bits (certified_bits _ _ 26274 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b468 : blockOK 1024 52983012 53034753 = true := by
  have ha : logLo 52983012 1024 = (91058745076011/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26274 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53034753 1024 = (2845910698419/160000000000 : Rat) := hi_bits (certified_bits _ _ 26276 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b469 : blockOK 1024 53034753 53086544 = true := by
  have ha : logLo 53034753 1024 = (45532838273907/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26276 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53086544 1024 = (1423009501333/80000000000 : Rat) := hi_bits (certified_bits _ _ 26277 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b470 : blockOK 1024 53086544 53138386 = true := by
  have ha : logLo 53086544 1024 = (182138284567431/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26277 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53138386 1024 = (71155890279/4000000000 : Rat) := hi_bits (certified_bits _ _ 26279 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b471 : blockOK 1024 53138386 53190278 = true := by
  have ha : logLo 53138386 1024 = (182152147511037/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26279 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53190278 1024 = (2846343915407/160000000000 : Rat) := hi_bits (certified_bits _ _ 26280 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b472 : blockOK 1024 53190278 53242221 = true := by
  have ha : logLo 53190278 1024 = (4553976974571/256000000000 : Rat) := lo_bits (certified_bits _ _ 26280 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53242221 1024 = (2846560523901/160000000000 : Rat) := hi_bits (certified_bits _ _ 26282 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b473 : blockOK 1024 53242221 53294215 = true := by
  have ha : logLo 53242221 1024 = (91086470963223/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26282 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 53294215 1024 = (711667207037/40000000000 : Rat) := hi_bits (certified_bits _ _ 26283 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=632) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N632
