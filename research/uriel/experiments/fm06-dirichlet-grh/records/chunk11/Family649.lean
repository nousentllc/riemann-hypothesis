import SieveBridge
import C11Sum649
namespace FM06.C11.N649
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨649, (26712975/1048576 : Rat), (1669561/65536 : Rat), (33153229633749/5120000000000 : Rat), (1036146731049/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (1864628922659937075653811676199903588741217606396197019407391139258880903130990621777867506155069073333385572018509924261635388849984017532168245428550877277111783240850027451289210243497615911177966513386988023332023115920220273240890478337606100820407676819703590643121438059791399013899/380525740349083338398836445961194116747891020567187664029825442726118031440916268564716822304918518896267992749338552216633947822051116615294743849575171534356299313250290012313972595830175855918355578865298993560562710355476264607916326246620845143493297601364061815650737600000000000000 : Rat)⟩
def anchor := endpoints base 0 (23068804611/1280000000 : Rat)
theorem core_eq : coreData 649 = base := by
  unfold coreData; simp only [show 649<NP by decide,ite_true,Sum649.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1540737358140+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 66642970≤q) (hi : q<67108864) :
    sumDiv q (wList anchor) 0 ≤ 1540737358140 ∨ Ankeny.Checker.checkGen q 649=true := by
  apply Or.inl
  apply (divisor_bound anchor 99007153704 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b703 : blockOK 1024 66642970 66708051 = true := by
  have ha : logLo 66642970 1024 = (184467259093239/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26613 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66708051 1024 = (360328229769/20000000000 : Rat) := hi_bits (certified_bits _ _ 26615 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b704 : blockOK 1024 66708051 66773195 = true := by
  have ha : logLo 66708051 1024 = (36896224407369/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26615 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66773195 1024 = (2882734142399/160000000000 : Rat) := hi_bits (certified_bits _ _ 26616 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b705 : blockOK 1024 66773195 66838403 = true := by
  have ha : logLo 66773195 1024 = (23061006688581/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26616 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66838403 1024 = (2882950750893/160000000000 : Rat) := hi_bits (certified_bits _ _ 26618 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b706 : blockOK 1024 66838403 66903674 = true := by
  have ha : logLo 66838403 1024 = (92250958226127/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26618 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66903674 1024 = (144152952757/8000000000 : Rat) := hi_bits (certified_bits _ _ 26619 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b707 : blockOK 1024 66903674 66969009 = true := by
  have ha : logLo 66903674 1024 = (184508847924057/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26619 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66969009 1024 = (2883167359387/160000000000 : Rat) := hi_bits (certified_bits _ _ 26620 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b708 : blockOK 1024 66969009 67034408 = true := by
  have ha : logLo 66969009 1024 = (9225788969793/512000000000 : Rat) := lo_bits (certified_bits _ _ 26620 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 67034408 1024 = (2883383967881/160000000000 : Rat) := hi_bits (certified_bits _ _ 26622 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b709 : blockOK 1024 67034408 67099871 = true := by
  have ha : logLo 67034408 1024 = (92264821169733/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26622 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 67099871 1024 = (1407955211/78125000 : Rat) := hi_bits (certified_bits _ _ 26623 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b710 : blockOK 1024 67099871 67108864 = true := by
  have ha : logLo 67099871 1024 = (184536573811269/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26623 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 67108864 1024 = (23068804611/1280000000 : Rat) := hi_bits (certified_bits _ _ 26624 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=649) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N649
