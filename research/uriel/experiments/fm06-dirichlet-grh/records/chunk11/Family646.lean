import SieveBridge
import C11Sum646
namespace FM06.C11.N646
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨646, (26651163/1048576 : Rat), (6662791/262144 : Rat), (66257938964877/10240000000000 : Rat), (25884715033/4000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (11516882117789308978614091692286549571926593951559166910003640498389602861101354535606897726252684959748842790012436928629894169437356956282270732695356113676808642244291841642358680529641851974136038621874098971117196956933058862882292564365574740663716180975886507947881975356509842243/2352554808958784163207644179049113550218800745392195759071563788105830178923748182780320385192695634598256523952634016795263974170331478301667659039104615359235235321485564218324405538362756450808998941980210161116307328318245839925294134445878486203977110363920011225043200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1439038529889/80000000000 : Rat)
theorem core_eq : coreData 646 = base := by
  unfold coreData; simp only [show 646<NP by decide,ite_true,Sum646.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1533756243663+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 63903759≤q) (hi : q<64846268) :
    sumDiv q (wList anchor) 0 ≤ 1533756243663 ∨ Ankeny.Checker.checkGen q 646=true := by
  apply Or.inl
  apply (divisor_bound anchor 98820575560 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b660 : blockOK 1024 63903759 63966165 = true := by
  have ha : logLo 63903759 1024 = (184037507841453/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26551 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63966165 1024 = (1437955487419/80000000000 : Rat) := hi_bits (certified_bits _ _ 26553 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b661 : blockOK 1024 63966165 64028631 = true := by
  have ha : logLo 63966165 1024 = (184051370785059/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26553 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64028631 1024 = (575203855817/32000000000 : Rat) := hi_bits (certified_bits _ _ 26554 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b662 : blockOK 1024 64028631 64091158 = true := by
  have ha : logLo 64028631 1024 = (92029151128431/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26554 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64091158 1024 = (2876235887579/160000000000 : Rat) := hi_bits (certified_bits _ _ 26556 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b663 : blockOK 1024 64091158 64153747 = true := by
  have ha : logLo 64091158 1024 = (46018041300117/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26556 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64153747 1024 = (1438172095913/80000000000 : Rat) := hi_bits (certified_bits _ _ 26557 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b664 : blockOK 1024 64153747 64216397 = true := by
  have ha : logLo 64153747 1024 = (184079096672271/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26557 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64216397 1024 = (2876452496073/160000000000 : Rat) := hi_bits (certified_bits _ _ 26558 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b665 : blockOK 1024 64216397 64279108 = true := by
  have ha : logLo 64216397 1024 = (92043014072037/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26558 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64279108 1024 = (2876669104567/160000000000 : Rat) := hi_bits (certified_bits _ _ 26560 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b666 : blockOK 1024 64279108 64341880 = true := by
  have ha : logLo 64279108 1024 = (575312159649/32000000000 : Rat) := lo_bits (certified_bits _ _ 26560 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64341880 1024 = (1438388704407/80000000000 : Rat) := hi_bits (certified_bits _ _ 26561 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b667 : blockOK 1024 64341880 64404713 = true := by
  have ha : logLo 64341880 1024 = (184106822559483/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26561 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64404713 1024 = (719248504327/40000000000 : Rat) := hi_bits (certified_bits _ _ 26563 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b668 : blockOK 1024 64404713 64467608 = true := by
  have ha : logLo 64404713 1024 = (184120685503089/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26563 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64467608 1024 = (575420464311/32000000000 : Rat) := hi_bits (certified_bits _ _ 26564 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b669 : blockOK 1024 64467608 64530564 = true := by
  have ha : logLo 64467608 1024 = (46031904243723/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26564 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64530564 1024 = (2877318930049/160000000000 : Rat) := hi_bits (certified_bits _ _ 26566 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b670 : blockOK 1024 64530564 64593582 = true := by
  have ha : logLo 64530564 1024 = (92070739959249/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26566 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64593582 1024 = (359678404287/20000000000 : Rat) := hi_bits (certified_bits _ _ 26567 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b671 : blockOK 1024 64593582 64656661 = true := by
  have ha : logLo 64593582 1024 = (184148411390301/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26567 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64656661 1024 = (287764384279/16000000000 : Rat) := hi_bits (certified_bits _ _ 26569 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b672 : blockOK 1024 64656661 64719802 = true := by
  have ha : logLo 64656661 1024 = (184162274333907/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26569 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64719802 1024 = (2877752147037/160000000000 : Rat) := hi_bits (certified_bits _ _ 26570 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b673 : blockOK 1024 64719802 64783004 = true := by
  have ha : logLo 64719802 1024 = (18416920580571/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26570 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64783004 1024 = (719465112821/40000000000 : Rat) := hi_bits (certified_bits _ _ 26571 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b674 : blockOK 1024 64783004 64846268 = true := by
  have ha : logLo 64783004 1024 = (184176137277513/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26571 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 64846268 1024 = (1439038529889/80000000000 : Rat) := hi_bits (certified_bits _ _ 26573 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=646) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N646
