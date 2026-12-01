import SieveBridge
import C11Sum624
namespace FM06.C11.N624
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨624, (6548355/262144 : Rat), (26193421/1048576 : Rat), (16476108475731/2560000000000 : Rat), (1029865084723/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (70351843902872705841460736668338293093531951024741129319543253287721019597808501771146251598595860913294710447597709000194584920193443150106808031681561332926122415301885206928149450539874199338921440023639312472280001611776041444201589545499087065574528172489819842944081534923/14473093614837320166176276514048752265756663496518493521995769660088314214208157573960111461865607650106834582443133888351836763981677095411713082704568075156333459561262936672001305952407518312792810872677245184431928623676635679499819289000638512045466297282775040000000000000 : Rat)⟩
def anchor := endpoints base 0 (2828582018899/160000000000 : Rat)
theorem core_eq : coreData 624 = base := by
  unfold coreData; simp only [show 624<NP by decide,ite_true,Sum624.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1490528594716+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 46943179≤q) (hi : q<47589064) :
    sumDiv q (wList anchor) 0 ≤ 1490528594716 ∨ Ankeny.Checker.checkGen q 624=true := by
  apply Or.inl
  apply (divisor_bound anchor 97454628343 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b344 : blockOK 1024 46943179 46989021 = true := by
  have ha : logLo 46943179 1024 = (11305230510693/640000000000 : Rat) := lo_bits (certified_bits _ _ 26096 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46989021 1024 = (1413262119103/80000000000 : Rat) := hi_bits (certified_bits _ _ 26097 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b345 : blockOK 1024 46989021 47034908 = true := by
  have ha : logLo 46989021 1024 = (180890619642891/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26097 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47034908 1024 = (2826632542453/160000000000 : Rat) := hi_bits (certified_bits _ _ 26098 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b346 : blockOK 1024 47034908 47080840 = true := by
  have ha : logLo 47034908 1024 = (90448775557347/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26098 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47080840 1024 = (2826849150947/160000000000 : Rat) := hi_bits (certified_bits _ _ 26100 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b347 : blockOK 1024 47080840 47126817 = true := by
  have ha : logLo 47080840 1024 = (1809114140583/102400000000 : Rat) := lo_bits (certified_bits _ _ 26100 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47126817 1024 = (1413478727597/80000000000 : Rat) := hi_bits (certified_bits _ _ 26101 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b348 : blockOK 1024 47126817 47172839 = true := by
  have ha : logLo 47126817 1024 = (180918345530103/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26101 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47172839 1024 = (353396757961/20000000000 : Rat) := hi_bits (certified_bits _ _ 26103 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b349 : blockOK 1024 47172839 47218906 = true := by
  have ha : logLo 47172839 1024 = (180932208473709/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26103 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47218906 1024 = (565456473587/32000000000 : Rat) := hi_bits (certified_bits _ _ 26104 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b350 : blockOK 1024 47218906 47265018 = true := by
  have ha : logLo 47218906 1024 = (22617392493189/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26104 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47265018 1024 = (2827498976429/160000000000 : Rat) := hi_bits (certified_bits _ _ 26106 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b351 : blockOK 1024 47265018 47311175 = true := by
  have ha : logLo 47265018 1024 = (90476501444559/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26106 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47311175 1024 = (706901820169/40000000000 : Rat) := hi_bits (certified_bits _ _ 26107 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b352 : blockOK 1024 47311175 47357377 = true := by
  have ha : logLo 47311175 1024 = (180959934360921/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26107 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47357377 1024 = (282782388917/16000000000 : Rat) := hi_bits (certified_bits _ _ 26109 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b353 : blockOK 1024 47357377 47403624 = true := by
  have ha : logLo 47357377 1024 = (180973797304527/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26109 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47403624 1024 = (2827932193417/160000000000 : Rat) := hi_bits (certified_bits _ _ 26110 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b354 : blockOK 1024 47403624 47449916 = true := by
  have ha : logLo 47403624 1024 = (18098072877633/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26110 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47449916 1024 = (5523516597/312500000 : Rat) := hi_bits (certified_bits _ _ 26111 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b355 : blockOK 1024 47449916 47496253 = true := by
  have ha : logLo 47449916 1024 = (180987660248133/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26111 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47496253 1024 = (1414128553079/80000000000 : Rat) := hi_bits (certified_bits _ _ 26113 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b356 : blockOK 1024 47496253 47542636 = true := by
  have ha : logLo 47496253 1024 = (181001523191739/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26113 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47542636 1024 = (565673082081/32000000000 : Rat) := hi_bits (certified_bits _ _ 26114 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b357 : blockOK 1024 47542636 47589064 = true := by
  have ha : logLo 47542636 1024 = (90504227331771/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26114 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 47589064 1024 = (2828582018899/160000000000 : Rat) := hi_bits (certified_bits _ _ 26116 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=624) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N624
