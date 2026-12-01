import SieveBridge
import C11Sum648
namespace FM06.C11.N648
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨648, (26692387/1048576 : Rat), (6673097/262144 : Rat), (16573149080973/2560000000000 : Rat), (207186024511/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (59649206686299193843636084252474430696780536074891141141312932986836557032563765426276236444143810785201671253673938818321940592100266702217994384206042864091072206492173903070349580878700330850564407718601178076514830975420611018748041667500525089508197928997726673691178286375110605550393/12176823691170666828762766270758211735932512658150005248954414167235777006109320594070938313757392604680575767978833670932286330305635731689431803186405489099401578024009280394047123066565627389387378523689567793938006731375240467453322439891867044591785523243649978100823603200000000000000 : Rat)⟩
def anchor := endpoints base 0 (1441204614829/80000000000 : Rat)
theorem core_eq : coreData 648 = base := by
  unfold coreData; simp only [show 648<NP by decide,ite_true,Sum648.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1537780245884+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 65674348≤q) (hi : q<66642970) :
    sumDiv q (wList anchor) 0 ≤ 1537780245884 ∨ Ankeny.Checker.checkGen q 648=true := by
  apply Or.inl
  apply (divisor_bound anchor 98949990199 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b688 : blockOK 1024 65674348 65738483 = true := by
  have ha : logLo 65674348 1024 = (5760053068293/320000000000 : Rat) := lo_bits (certified_bits _ _ 26592 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65738483 1024 = (1440121572359/80000000000 : Rat) := hi_bits (certified_bits _ _ 26593 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b689 : blockOK 1024 65738483 65802680 = true := by
  have ha : logLo 65738483 1024 = (184328629657179/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26593 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65802680 1024 = (576070289793/32000000000 : Rat) := hi_bits (certified_bits _ _ 26594 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b690 : blockOK 1024 65802680 65866940 = true := by
  have ha : logLo 65802680 1024 = (92167780564491/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26594 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65866940 1024 = (2880568057459/160000000000 : Rat) := hi_bits (certified_bits _ _ 26596 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b691 : blockOK 1024 65866940 65931263 = true := by
  have ha : logLo 65866940 1024 = (46087356018147/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26596 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65931263 1024 = (1440338180853/80000000000 : Rat) := hi_bits (certified_bits _ _ 26597 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b692 : blockOK 1024 65931263 65995648 = true := by
  have ha : logLo 65931263 1024 = (184356355544391/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26597 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 65995648 1024 = (14404464851/800000000 : Rat) := hi_bits (certified_bits _ _ 26599 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b693 : blockOK 1024 65995648 66060096 = true := by
  have ha : logLo 65995648 1024 = (184370218487997/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26599 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66060096 1024 = (2881001274447/160000000000 : Rat) := hi_bits (certified_bits _ _ 26600 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b694 : blockOK 1024 66060096 66124607 = true := by
  have ha : logLo 66060096 1024 = (921885749799/51200000000 : Rat) := lo_bits (certified_bits _ _ 26600 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66124607 1024 = (2881217882941/160000000000 : Rat) := hi_bits (certified_bits _ _ 26602 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b695 : blockOK 1024 66124607 66189181 = true := by
  have ha : logLo 66124607 1024 = (92195506451703/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26602 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66189181 1024 = (720331546797/40000000000 : Rat) := hi_bits (certified_bits _ _ 26603 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b696 : blockOK 1024 66189181 66253818 = true := by
  have ha : logLo 66189181 1024 = (184397944375209/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26603 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66253818 1024 = (1440771397841/80000000000 : Rat) := hi_bits (certified_bits _ _ 26605 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b697 : blockOK 1024 66253818 66318518 = true := by
  have ha : logLo 66253818 1024 = (36882361463763/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26605 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66318518 1024 = (2881651099929/160000000000 : Rat) := hi_bits (certified_bits _ _ 26606 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b698 : blockOK 1024 66318518 66383282 = true := by
  have ha : logLo 66318518 1024 = (92209369395309/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26606 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66383282 1024 = (180109962761/10000000000 : Rat) := hi_bits (certified_bits _ _ 26607 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b699 : blockOK 1024 66383282 66448109 = true := by
  have ha : logLo 66383282 1024 = (184425670262421/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26607 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66448109 1024 = (288197601267/16000000000 : Rat) := hi_bits (certified_bits _ _ 26609 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b700 : blockOK 1024 66448109 66512999 = true := by
  have ha : logLo 66448109 1024 = (184439533206027/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26609 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66512999 1024 = (2882084316917/160000000000 : Rat) := hi_bits (certified_bits _ _ 26610 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b701 : blockOK 1024 66512999 66577953 = true := by
  have ha : logLo 66512999 1024 = (18444646467783/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26610 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66577953 1024 = (2882300925411/160000000000 : Rat) := hi_bits (certified_bits _ _ 26612 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b702 : blockOK 1024 66577953 66642970 = true := by
  have ha : logLo 66577953 1024 = (46115081905359/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26612 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 66642970 1024 = (1441204614829/80000000000 : Rat) := hi_bits (certified_bits _ _ 26613 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=648) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N648
