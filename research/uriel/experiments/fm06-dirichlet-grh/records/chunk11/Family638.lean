import SieveBridge
import C11Sum638
namespace FM06.C11.N638
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨638, (13242813/524288 : Rat), (26485627/1048576 : Rat), (66133172472423/10240000000000 : Rat), (516719562437/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (55743176678168331146920018161982556553715018629474228683214390127661370221071947416822636451005411742695435565293792031542592649098528086575360776791688675873835100962465225594281336978082715190949074432164176010764937095983701991835471863617834374028309802343122069510055595020697/11415652588702936281071538100455953349615568332878961765474163319394657836456684286461037915546498034021765776902021854437511247590547809005988693983228069279558016228946141300041030069961430069215329575824177139220683701924946392205482464199253626375861541981788812800000000000000 : Rat)⟩
def anchor := endpoints base 0 (357512319347/20000000000 : Rat)
theorem core_eq : coreData 638 = base := by
  unfold coreData; simp only [show 638<NP by decide,ite_true,Sum638.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1518126380498+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 57174346≤q) (hi : q<57961002) :
    sumDiv q (wList anchor) 0 ≤ 1518126380498 ∨ Ankeny.Checker.checkGen q 638=true := by
  apply Or.inl
  apply (divisor_bound anchor 98332621910 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b546 : blockOK 1024 57174346 57230180 = true := by
  have ha : logLo 57174346 1024 = (182900746465761/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26387 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57230180 1024 = (2858040774083/160000000000 : Rat) := hi_bits (certified_bits _ _ 26388 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b547 : blockOK 1024 57230180 57286068 = true := by
  have ha : logLo 57230180 1024 = (45726919484391/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26388 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57286068 1024 = (2858257382577/160000000000 : Rat) := hi_bits (certified_bits _ _ 26390 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b548 : blockOK 1024 57286068 57342011 = true := by
  have ha : logLo 57286068 1024 = (18292154088117/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26390 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57342011 1024 = (357295710853/20000000000 : Rat) := hi_bits (certified_bits _ _ 26391 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b549 : blockOK 1024 57342011 57398009 = true := by
  have ha : logLo 57342011 1024 = (182928472352973/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26391 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57398009 1024 = (1429291147659/80000000000 : Rat) := hi_bits (certified_bits _ _ 26393 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b550 : blockOK 1024 57398009 57454061 = true := by
  have ha : logLo 57398009 1024 = (182942335296579/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26393 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57454061 1024 = (571738119913/32000000000 : Rat) := hi_bits (certified_bits _ _ 26394 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b551 : blockOK 1024 57454061 57510168 = true := by
  have ha : logLo 57454061 1024 = (91474633384191/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26394 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57510168 1024 = (714699725953/40000000000 : Rat) := hi_bits (certified_bits _ _ 26395 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b552 : blockOK 1024 57510168 57566330 = true := by
  have ha : logLo 57510168 1024 = (36591239648037/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26395 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57566330 1024 = (1429507756153/80000000000 : Rat) := hi_bits (certified_bits _ _ 26397 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b553 : blockOK 1024 57566330 57622547 = true := by
  have ha : logLo 57566330 1024 = (182970061183791/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26397 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57622547 1024 = (2859123816553/160000000000 : Rat) := hi_bits (certified_bits _ _ 26398 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b554 : blockOK 1024 57622547 57678819 = true := by
  have ha : logLo 57622547 1024 = (91488496327797/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26398 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57678819 1024 = (2859340425047/160000000000 : Rat) := hi_bits (certified_bits _ _ 26400 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b555 : blockOK 1024 57678819 57735145 = true := by
  have ha : logLo 57678819 1024 = (228738569499/12800000000 : Rat) := lo_bits (certified_bits _ _ 26400 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57735145 1024 = (1429724364647/80000000000 : Rat) := hi_bits (certified_bits _ _ 26401 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b556 : blockOK 1024 57735145 57791526 = true := by
  have ha : logLo 57735145 1024 = (182997787071003/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26401 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57791526 1024 = (714916334447/40000000000 : Rat) := hi_bits (certified_bits _ _ 26403 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b557 : blockOK 1024 57791526 57847963 = true := by
  have ha : logLo 57791526 1024 = (183011650014609/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26403 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57847963 1024 = (571954728407/32000000000 : Rat) := hi_bits (certified_bits _ _ 26404 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b558 : blockOK 1024 57847963 57904455 = true := by
  have ha : logLo 57847963 1024 = (45754645371603/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26404 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57904455 1024 = (2859990250529/160000000000 : Rat) := hi_bits (certified_bits _ _ 26406 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b559 : blockOK 1024 57904455 57961002 = true := by
  have ha : logLo 57904455 1024 = (91516222215009/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26406 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57961002 1024 = (357512319347/20000000000 : Rat) := hi_bits (certified_bits _ _ 26407 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=638) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N638
