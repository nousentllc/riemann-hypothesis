import SieveBridge
import C11Sum637
namespace FM06.C11.N637
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨637, (26464861/1048576 : Rat), (13232431/524288 : Rat), (33056189028507/5120000000000 : Rat), (1033114212133/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (13931342007490510837336571377040464052878530372141696605038068601836553343884542660244809207738567735802686681201357863400074204104446717614579843615882986168154748371587975877488170632391769637826471645610442373443650518994611727647996977118864615502212497260012185412297330634393/2853913147175734070267884525113988337403892083219740441368540829848664459114171071615259478886624508505441444225505463609377811897636952251497173495807017319889504057236535325010257517490357517303832393956044284805170925481236598051370616049813406593965385495447203200000000000000 : Rat)⟩
def anchor := endpoints base 0 (714483117459/40000000000 : Rat)
theorem core_eq : coreData 637 = base := by
  unfold coreData; simp only [show 637<NP by decide,ite_true,Sum637.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1516119167375+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 56398367≤q) (hi : q<57174346) :
    sumDiv q (wList anchor) 0 ≤ 1516119167375 ∨ Ankeny.Checker.checkGen q 637=true := by
  apply Or.inl
  apply (divisor_bound anchor 98260323412 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b532 : blockOK 1024 56398367 56453443 = true := by
  have ha : logLo 56398367 1024 = (182762117029701/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26367 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56453443 1024 = (2855874689143/160000000000 : Rat) := hi_bits (certified_bits _ _ 26368 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b533 : blockOK 1024 56453443 56508573 = true := by
  have ha : logLo 56453443 1024 = (713941595709/40000000000 : Rat) := lo_bits (certified_bits _ _ 26368 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56508573 1024 = (2856091297637/160000000000 : Rat) := hi_bits (certified_bits _ _ 26370 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b534 : blockOK 1024 56508573 56563757 = true := by
  have ha : logLo 56508573 1024 = (18278291144511/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26370 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56563757 1024 = (714049900471/40000000000 : Rat) := hi_bits (certified_bits _ _ 26371 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b535 : blockOK 1024 56563757 56618995 = true := by
  have ha : logLo 56563757 1024 = (182789842916913/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26371 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56618995 1024 = (2856307906131/160000000000 : Rat) := hi_bits (certified_bits _ _ 26372 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b536 : blockOK 1024 56618995 56674286 = true := by
  have ha : logLo 56618995 1024 = (45699193597179/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26372 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56674286 1024 = (22852196117/1280000000 : Rat) := hi_bits (certified_bits _ _ 26374 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b537 : blockOK 1024 56674286 56729631 = true := by
  have ha : logLo 56674286 1024 = (91405318666161/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26374 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56729631 1024 = (357079102359/20000000000 : Rat) := hi_bits (certified_bits _ _ 26375 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b538 : blockOK 1024 56729631 56785031 = true := by
  have ha : logLo 56729631 1024 = (1462540550433/81920000000 : Rat) := lo_bits (certified_bits _ _ 26375 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56785031 1024 = (1428424713683/80000000000 : Rat) := hi_bits (certified_bits _ _ 26377 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b539 : blockOK 1024 56785031 56840485 = true := by
  have ha : logLo 56785031 1024 = (182831431747731/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26377 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56840485 1024 = (2856957731613/160000000000 : Rat) := hi_bits (certified_bits _ _ 26378 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b540 : blockOK 1024 56840485 56895993 = true := by
  have ha : logLo 56840485 1024 = (91419181609767/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26378 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56895993 1024 = (2857174340107/160000000000 : Rat) := hi_bits (certified_bits _ _ 26380 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b541 : blockOK 1024 56895993 56951555 = true := by
  have ha : logLo 56895993 1024 = (9142611308157/512000000000 : Rat) := lo_bits (certified_bits _ _ 26380 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56951555 1024 = (1428641322177/80000000000 : Rat) := hi_bits (certified_bits _ _ 26381 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b542 : blockOK 1024 56951555 57007171 = true := by
  have ha : logLo 56951555 1024 = (182859157634943/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26381 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57007171 1024 = (2857390948601/160000000000 : Rat) := hi_bits (certified_bits _ _ 26382 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b543 : blockOK 1024 57007171 57062842 = true := by
  have ha : logLo 57007171 1024 = (91433044553373/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26382 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57062842 1024 = (571521511419/32000000000 : Rat) := hi_bits (certified_bits _ _ 26384 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b544 : blockOK 1024 57062842 57118567 = true := by
  have ha : logLo 57062842 1024 = (11429997003147/640000000000 : Rat) := lo_bits (certified_bits _ _ 26384 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57118567 1024 = (1428857930671/80000000000 : Rat) := hi_bits (certified_bits _ _ 26385 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b545 : blockOK 1024 57118567 57174346 = true := by
  have ha : logLo 57118567 1024 = (36577376704431/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26385 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 57174346 1024 = (714483117459/40000000000 : Rat) := hi_bits (certified_bits _ _ 26387 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=637) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N637
