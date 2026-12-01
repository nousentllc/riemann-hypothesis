import SieveBridge
import C11Sum645
namespace FM06.C11.N645
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨645, (26630527/1048576 : Rat), (208051/8192 : Rat), (66244076021271/10240000000000 : Rat), (517585996413/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5756614748422220102760810714085323565959670973287933141112559377957134259870853364845804867962224446118507437143680435573927066157541042231281591661900479730900014738185677964124456768664788921143813387118500854877851431098885902965609265427877110508880041925650591808822667743030668809/1176277404479392081603822089524556775109400372696097879535781894052915089461874091390160192596347817299128261976317008397631987085165739150833829519552307679617617660742782109162202769181378225404499470990105080558153664159122919962647067222939243101988555181960005612521600000000000000 : Rat)⟩
def anchor := endpoints base 0 (359461795793/20000000000 : Rat)
theorem core_eq : coreData 645 = base := by
  unfold coreData; simp only [show 645<NP by decide,ite_true,Sum645.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1531925943488+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 63036446≤q) (hi : q<63903759) :
    sumDiv q (wList anchor) 0 ≤ 1531925943488 ∨ Ankeny.Checker.checkGen q 645=true := by
  apply Or.inl
  apply (divisor_bound anchor 98763378847 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b646 : blockOK 1024 63036446 63098005 = true := by
  have ha : logLo 63036446 1024 = (183898878405393/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26531 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63098005 1024 = (2873636585651/160000000000 : Rat) := hi_bits (certified_bits _ _ 26532 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b647 : blockOK 1024 63098005 63159624 = true := by
  have ha : logLo 63098005 1024 = (45976452469299/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26532 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63159624 1024 = (574770638829/32000000000 : Rat) := hi_bits (certified_bits _ _ 26534 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b648 : blockOK 1024 63159624 63221303 = true := by
  have ha : logLo 63159624 1024 = (91959836410401/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26534 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63221303 1024 = (359245187299/20000000000 : Rat) := hi_bits (certified_bits _ _ 26535 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b649 : blockOK 1024 63221303 63283042 = true := by
  have ha : logLo 63221303 1024 = (36785320858521/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26535 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63283042 1024 = (1437089053443/80000000000 : Rat) := hi_bits (certified_bits _ _ 26537 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b650 : blockOK 1024 63283042 63344841 = true := by
  have ha : logLo 63283042 1024 = (183940467236211/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26537 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63344841 1024 = (2874286411133/160000000000 : Rat) := hi_bits (certified_bits _ _ 26538 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b651 : blockOK 1024 63344841 63406701 = true := by
  have ha : logLo 63344841 1024 = (91973699354007/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26538 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63406701 1024 = (2874503019627/160000000000 : Rat) := hi_bits (certified_bits _ _ 26540 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b652 : blockOK 1024 63406701 63468621 = true := by
  have ha : logLo 63406701 1024 = (9198063082581/512000000000 : Rat) := lo_bits (certified_bits _ _ 26540 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63468621 1024 = (1437305661937/80000000000 : Rat) := hi_bits (certified_bits _ _ 26541 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b653 : blockOK 1024 63468621 63530602 = true := by
  have ha : logLo 63468621 1024 = (183968193123423/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26541 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63530602 1024 = (179676745773/10000000000 : Rat) := hi_bits (certified_bits _ _ 26543 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b654 : blockOK 1024 63530602 63592643 = true := by
  have ha : logLo 63530602 1024 = (183982056067029/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26543 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63592643 1024 = (574987247323/32000000000 : Rat) := hi_bits (certified_bits _ _ 26544 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b655 : blockOK 1024 63592643 63654745 = true := by
  have ha : logLo 63592643 1024 = (11499311721177/640000000000 : Rat) := lo_bits (certified_bits _ _ 26544 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63654745 1024 = (1437522270431/80000000000 : Rat) := hi_bits (certified_bits _ _ 26545 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b656 : blockOK 1024 63654745 63716907 = true := by
  have ha : logLo 63654745 1024 = (36799183802127/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26545 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63716907 1024 = (718815287339/40000000000 : Rat) := hi_bits (certified_bits _ _ 26547 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b657 : blockOK 1024 63716907 63779130 = true := by
  have ha : logLo 63716907 1024 = (184009781954241/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26547 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63779130 1024 = (2875369453603/160000000000 : Rat) := hi_bits (certified_bits _ _ 26548 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b658 : blockOK 1024 63779130 63841414 = true := by
  have ha : logLo 63779130 1024 = (46004178356511/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26548 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63841414 1024 = (2875586062097/160000000000 : Rat) := hi_bits (certified_bits _ _ 26550 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b659 : blockOK 1024 63841414 63903759 = true := by
  have ha : logLo 63841414 1024 = (3680611527393/204800000000 : Rat) := lo_bits (certified_bits _ _ 26550 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63903759 1024 = (359461795793/20000000000 : Rat) := hi_bits (certified_bits _ _ 26551 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=645) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N645
