import SieveBridge
import C11Sum639
namespace FM06.C11.N639
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨639, (26506375/1048576 : Rat), (3313297/131072 : Rat), (66147035416029/10240000000000 : Rat), (129206966671/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6970116198407075299283325372846369279304747336266054939386651605128397981586461307817275088060452815503546580127898825568262744168934194442138284360900802358872318070676734218009218938321462352595690379973803095109866629905503337154727269224861036964101303750256790349040950858759/1426956573587867035133942262556994168701946041609870220684270414924332229557085535807629739443312254252720722112752731804688905948818476125748586747903508659944752028618267662505128758745178758651916196978022142402585462740618299025685308024906703296982692747723601600000000000000 : Rat)⟩
def anchor := endpoints base 0 (286248124821/16000000000 : Rat)
theorem core_eq : coreData 639 = base := by
  unfold coreData; simp only [show 639<NP by decide,ite_true,Sum639.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1519968830844+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 57961002≤q) (hi : q<58815861) :
    sumDiv q (wList anchor) 0 ≤ 1519968830844 ∨ Ankeny.Checker.checkGen q 639=true := by
  apply Or.inl
  apply (divisor_bound anchor 98389898591 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b560 : blockOK 1024 57961002 58017604 = true := by
  have ha : logLo 57961002 1024 = (183039375901821/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26407 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58017604 1024 = (2860206859023/160000000000 : Rat) := hi_bits (certified_bits _ _ 26408 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b561 : blockOK 1024 58017604 58074261 = true := by
  have ha : logLo 58017604 1024 = (22880788421703/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26408 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58074261 1024 = (2860423467517/160000000000 : Rat) := hi_bits (certified_bits _ _ 26410 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b562 : blockOK 1024 58074261 58130974 = true := by
  have ha : logLo 58074261 1024 = (18306017031723/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26410 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58130974 1024 = (715132942941/40000000000 : Rat) := hi_bits (certified_bits _ _ 26411 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b563 : blockOK 1024 58130974 58187742 = true := by
  have ha : logLo 58130974 1024 = (183067101789033/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26411 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58187742 1024 = (1430374190129/80000000000 : Rat) := hi_bits (certified_bits _ _ 26413 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b564 : blockOK 1024 58187742 58244565 = true := by
  have ha : logLo 58187742 1024 = (183080964732639/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26413 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58244565 1024 = (572171336901/32000000000 : Rat) := hi_bits (certified_bits _ _ 26414 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b565 : blockOK 1024 58244565 58301444 = true := by
  have ha : logLo 58244565 1024 = (91543948102221/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26414 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58301444 1024 = (2861073292999/160000000000 : Rat) := hi_bits (certified_bits _ _ 26416 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b566 : blockOK 1024 58301444 58358379 = true := by
  have ha : logLo 58301444 1024 = (11443859946753/640000000000 : Rat) := lo_bits (certified_bits _ _ 26416 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58358379 1024 = (1430590798623/80000000000 : Rat) := hi_bits (certified_bits _ _ 26417 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b567 : blockOK 1024 58358379 58415369 = true := by
  have ha : logLo 58358379 1024 = (183108690619851/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26417 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58415369 1024 = (143069910287/8000000000 : Rat) := hi_bits (certified_bits _ _ 26419 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b568 : blockOK 1024 58415369 58472415 = true := by
  have ha : logLo 58415369 1024 = (183122553563457/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26419 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58472415 1024 = (2861506509987/160000000000 : Rat) := hi_bits (certified_bits _ _ 26420 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b569 : blockOK 1024 58472415 58529516 = true := by
  have ha : logLo 58472415 1024 = (9156474251763/512000000000 : Rat) := lo_bits (certified_bits _ _ 26420 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58529516 1024 = (1430807407117/80000000000 : Rat) := hi_bits (certified_bits _ _ 26421 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b570 : blockOK 1024 58529516 58586673 = true := by
  have ha : logLo 58529516 1024 = (183136416507063/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26421 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58586673 1024 = (357728927841/20000000000 : Rat) := hi_bits (certified_bits _ _ 26423 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b571 : blockOK 1024 58586673 58643886 = true := by
  have ha : logLo 58586673 1024 = (183150279450669/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26423 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58643886 1024 = (114477589079/6400000000 : Rat) := hi_bits (certified_bits _ _ 26424 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b572 : blockOK 1024 58643886 58701155 = true := by
  have ha : logLo 58643886 1024 = (22894651365309/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26424 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58701155 1024 = (2862156335469/160000000000 : Rat) := hi_bits (certified_bits _ _ 26426 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b573 : blockOK 1024 58701155 58758480 = true := by
  have ha : logLo 58701155 1024 = (91585536933039/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26426 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58758480 1024 = (715566159929/40000000000 : Rat) := hi_bits (certified_bits _ _ 26427 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b574 : blockOK 1024 58758480 58815861 = true := by
  have ha : logLo 58758480 1024 = (183178005337881/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26427 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58815861 1024 = (286248124821/16000000000 : Rat) := hi_bits (certified_bits _ _ 26429 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=639) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N639
