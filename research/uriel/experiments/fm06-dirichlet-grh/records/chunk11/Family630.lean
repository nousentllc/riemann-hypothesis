import SieveBridge
import C11Sum630
namespace FM06.C11.N630
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨630, (3289881/131072 : Rat), (26319049/1048576 : Rat), (33000737254083/5120000000000 : Rat), (1031381344181/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (88113010508887395958651315864434342620430652070325053783692410129463995719557234466531639839459688849544779020375969489773564781864914759571266058736503854778508126737921283591749331973585976516741112296145835351658981156380253436227003301303165955823106805983894601987055848887/18091367018546650207720345642560940332195829370648116902494712075110392767760196967450139327332009562633543228053917360439795954977096369264641353380710093945416824451578670840001632440509397890991013590846556480539910779595794599374774111250798140056832871603468800000000000000 : Rat)⟩
def anchor := endpoints base 0 (1421060024887/80000000000 : Rat)
theorem core_eq : coreData 630 = base := by
  unfold coreData; simp only [show 630<NP by decide,ite_true,Sum630.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1502390528208+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 51053824≤q) (hi : q<51806811) :
    sumDiv q (wList anchor) 0 ≤ 1502390528208 ∨ Ankeny.Checker.checkGen q 630=true := by
  apply Or.inl
  apply (divisor_bound anchor 97829010979 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b430 : blockOK 1024 51053824 51103681 = true := by
  have ha : logLo 51053824 1024 = (9087159533733/512000000000 : Rat) := lo_bits (certified_bits _ _ 26220 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51103681 1024 = (1419976982417/80000000000 : Rat) := hi_bits (certified_bits _ _ 26221 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b431 : blockOK 1024 51103681 51153586 = true := by
  have ha : logLo 51103681 1024 = (181750122146463/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26221 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51153586 1024 = (2840062269081/160000000000 : Rat) := hi_bits (certified_bits _ _ 26222 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b432 : blockOK 1024 51153586 51203540 = true := by
  have ha : logLo 51153586 1024 = (90878526809133/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26222 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51203540 1024 = (113611155103/6400000000 : Rat) := hi_bits (certified_bits _ _ 26224 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b433 : blockOK 1024 51203540 51253543 = true := by
  have ha : logLo 51203540 1024 = (11360682285117/640000000000 : Rat) := lo_bits (certified_bits _ _ 26224 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51253543 1024 = (1420193590911/80000000000 : Rat) := hi_bits (certified_bits _ _ 26225 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b434 : blockOK 1024 51253543 51303595 = true := by
  have ha : logLo 51253543 1024 = (7271113921347/409600000000 : Rat) := lo_bits (certified_bits _ _ 26225 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51303595 1024 = (710150947579/40000000000 : Rat) := hi_bits (certified_bits _ _ 26227 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b435 : blockOK 1024 51303595 51353696 = true := by
  have ha : logLo 51303595 1024 = (181791710977281/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26227 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51353696 1024 = (2840712094563/160000000000 : Rat) := hi_bits (certified_bits _ _ 26228 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b436 : blockOK 1024 51353696 51403846 = true := by
  have ha : logLo 51353696 1024 = (45449660612271/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26228 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51403846 1024 = (2840928703057/160000000000 : Rat) := hi_bits (certified_bits _ _ 26230 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b437 : blockOK 1024 51403846 51454045 = true := by
  have ha : logLo 51403846 1024 = (18181250539269/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26230 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51454045 1024 = (355129625913/20000000000 : Rat) := hi_bits (certified_bits _ _ 26231 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b438 : blockOK 1024 51454045 51504293 = true := by
  have ha : logLo 51454045 1024 = (181819436864493/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26231 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51504293 1024 = (1420626807899/80000000000 : Rat) := hi_bits (certified_bits _ _ 26233 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b439 : blockOK 1024 51504293 51554590 = true := by
  have ha : logLo 51504293 1024 = (181833299808099/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26233 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51554590 1024 = (568272384009/32000000000 : Rat) := hi_bits (certified_bits _ _ 26234 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b440 : blockOK 1024 51554590 51604936 = true := by
  have ha : logLo 51554590 1024 = (90920115639951/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26234 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51604936 1024 = (710367556073/40000000000 : Rat) := hi_bits (certified_bits _ _ 26235 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b441 : blockOK 1024 51604936 51655331 = true := by
  have ha : logLo 51604936 1024 = (36369432550341/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26235 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51655331 1024 = (1420843416393/80000000000 : Rat) := hi_bits (certified_bits _ _ 26237 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b442 : blockOK 1024 51655331 51705775 = true := by
  have ha : logLo 51655331 1024 = (181861025695311/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26237 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51705775 1024 = (2841795137033/160000000000 : Rat) := hi_bits (certified_bits _ _ 26238 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b443 : blockOK 1024 51705775 51756268 = true := by
  have ha : logLo 51705775 1024 = (90933978583557/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26238 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51756268 1024 = (2842011745527/160000000000 : Rat) := hi_bits (certified_bits _ _ 26240 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b444 : blockOK 1024 51756268 51806811 = true := by
  have ha : logLo 51756268 1024 = (284190343923/16000000000 : Rat) := lo_bits (certified_bits _ _ 26240 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51806811 1024 = (1421060024887/80000000000 : Rat) := hi_bits (certified_bits _ _ 26241 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=630) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N630
