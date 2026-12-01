import SieveBridge
import C11Sum644
namespace FM06.C11.N644
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨644, (26609875/1048576 : Rat), (6652469/262144 : Rat), (33111640802931/5120000000000 : Rat), (206969416017/32000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (23019131064712528773099964003487651480470097572595172919900780848353176839115921277329567168271132257726697967337457353682671419968705885709191345237587541212744270604678631821358356649088568451115396239239330031811016950485619888910903441688700815665061662291167213454753809617123501361/4705109617917568326415288358098227100437601490784391518143127576211660357847496365560640770385391269196513047905268033590527948340662956603335318078209230718470470642971128436648811076725512901617997883960420322232614656636491679850588268891756972407954220727840022450086400000000000000 : Rat)⟩
def anchor := endpoints base 0 (718382070351/40000000000 : Rat)
theorem core_eq : coreData 644 = base := by
  unfold coreData; simp only [show 644<NP by decide,ite_true,Sum644.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1529930305038+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 62180906≤q) (hi : q<63036446) :
    sumDiv q (wList anchor) 0 ≤ 1529930305038 ∨ Ankeny.Checker.checkGen q 644=true := by
  apply Or.inl
  apply (divisor_bound anchor 98691129034 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b632 : blockOK 1024 62180906 62241629 = true := by
  have ha : logLo 62180906 1024 = (183760248969333/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26511 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62241629 1024 = (2871470500711/160000000000 : Rat) := hi_bits (certified_bits _ _ 26512 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b633 : blockOK 1024 62241629 62302411 = true := by
  have ha : logLo 62241629 1024 = (11485448777571/640000000000 : Rat) := lo_bits (certified_bits _ _ 26512 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62302411 1024 = (574337421841/32000000000 : Rat) := hi_bits (certified_bits _ _ 26514 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b634 : blockOK 1024 62302411 62363253 = true := by
  have ha : logLo 62302411 1024 = (91890521692371/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26514 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62363253 1024 = (717948853363/40000000000 : Rat) := hi_bits (certified_bits _ _ 26515 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b635 : blockOK 1024 62363253 62424154 = true := by
  have ha : logLo 62363253 1024 = (36757594971309/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26515 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62424154 1024 = (1436006010973/80000000000 : Rat) := hi_bits (certified_bits _ _ 26517 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b636 : blockOK 1024 62424154 62485115 = true := by
  have ha : logLo 62424154 1024 = (183801837800151/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26517 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62485115 1024 = (2872120326193/160000000000 : Rat) := hi_bits (certified_bits _ _ 26518 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b637 : blockOK 1024 62485115 62546135 = true := by
  have ha : logLo 62485115 1024 = (91904384635977/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26518 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62546135 1024 = (71805715761/4000000000 : Rat) := hi_bits (certified_bits _ _ 26519 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b638 : blockOK 1024 62546135 62607215 = true := by
  have ha : logLo 62546135 1024 = (183815700743757/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26519 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62607215 1024 = (1436222619467/80000000000 : Rat) := hi_bits (certified_bits _ _ 26521 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b639 : blockOK 1024 62607215 62668354 = true := by
  have ha : logLo 62607215 1024 = (183829563687363/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26521 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62668354 1024 = (2872553543181/160000000000 : Rat) := hi_bits (certified_bits _ _ 26522 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b640 : blockOK 1024 62668354 62729553 = true := by
  have ha : logLo 62668354 1024 = (91918247579583/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26522 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62729553 1024 = (114910806067/6400000000 : Rat) := hi_bits (certified_bits _ _ 26524 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b641 : blockOK 1024 62729553 62790812 = true := by
  have ha : logLo 62729553 1024 = (45962589525693/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26524 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62790812 1024 = (1436439227961/80000000000 : Rat) := hi_bits (certified_bits _ _ 26525 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b642 : blockOK 1024 62790812 62852131 = true := by
  have ha : logLo 62790812 1024 = (7354291582983/409600000000 : Rat) := lo_bits (certified_bits _ _ 26525 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62852131 1024 = (89784220763/5000000000 : Rat) := hi_bits (certified_bits _ _ 26527 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b643 : blockOK 1024 62852131 62913510 = true := by
  have ha : logLo 62852131 1024 = (183871152518181/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26527 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62913510 1024 = (2873203368663/160000000000 : Rat) := hi_bits (certified_bits _ _ 26528 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b644 : blockOK 1024 62913510 62974948 = true := by
  have ha : logLo 62913510 1024 = (5746190124687/320000000000 : Rat) := lo_bits (certified_bits _ _ 26528 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 62974948 1024 = (2873419977157/160000000000 : Rat) := hi_bits (certified_bits _ _ 26530 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b645 : blockOK 1024 62974948 63036446 = true := by
  have ha : logLo 62974948 1024 = (18389194693359/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26530 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 63036446 1024 = (718382070351/40000000000 : Rat) := hi_bits (certified_bits _ _ 26531 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=644) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N644
