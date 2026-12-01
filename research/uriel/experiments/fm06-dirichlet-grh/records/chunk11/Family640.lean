import SieveBridge
import C11Sum640
namespace FM06.C11.N640
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨640, (26527107/1048576 : Rat), (6631777/262144 : Rat), (13232179671927/2048000000000 : Rat), (516936170931/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (3569832129184254258813774702463640843034155488037958780039834510938478676269607795919097844458861689386857234457019827648574418625832228474134164371275242810960378554054611671577476143338185880111282895713141854953524655691626424827890055156680091129091007564771354418117921195674733/730601765676987921988578438429181014375396373304253552990346452441258101533227794333506426594975874177393009721729398684000719845795059776383276414926596433891713038652553043202625924477531524429781092852747336910123756923196569101150877708752232088055138686834484019200000000000000 : Rat)⟩
def anchor := endpoints base 0 (57292946663/3200000000 : Rat)
theorem core_eq : coreData 640 = base := by
  unfold coreData; simp only [show 640<NP by decide,ite_true,Sum640.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1522012865807+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 58815861≤q) (hi : q<59625102) :
    sumDiv q (wList anchor) 0 ≤ 1522012865807 ∨ Ankeny.Checker.checkGen q 640=true := by
  apply Or.inl
  apply (divisor_bound anchor 98447161624 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b575 : blockOK 1024 58815861 58873298 = true := by
  have ha : logLo 58815861 1024 = (183191868281487/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26429 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58873298 1024 = (2862589552457/160000000000 : Rat) := hi_bits (certified_bits _ _ 26430 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b576 : blockOK 1024 58873298 58930791 = true := by
  have ha : logLo 58873298 1024 = (18319879975329/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26430 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58930791 1024 = (2862806160951/160000000000 : Rat) := hi_bits (certified_bits _ _ 26432 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b577 : blockOK 1024 58930791 58988340 = true := by
  have ha : logLo 58930791 1024 = (2862697854639/160000000000 : Rat) := lo_bits (certified_bits _ _ 26432 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 58988340 1024 = (1431457232599/80000000000 : Rat) := hi_bits (certified_bits _ _ 26433 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b578 : blockOK 1024 58988340 59045945 = true := by
  have ha : logLo 58988340 1024 = (183219594168699/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26433 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59045945 1024 = (572604553889/32000000000 : Rat) := hi_bits (certified_bits _ _ 26434 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b579 : blockOK 1024 59045945 59103607 = true := by
  have ha : logLo 59045945 1024 = (91613262820251/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26434 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59103607 1024 = (2863239377939/160000000000 : Rat) := hi_bits (certified_bits _ _ 26436 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b580 : blockOK 1024 59103607 59161325 = true := by
  have ha : logLo 59103607 1024 = (45810097146027/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26436 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59161325 1024 = (1431673841093/80000000000 : Rat) := hi_bits (certified_bits _ _ 26437 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b581 : blockOK 1024 59161325 59219099 = true := by
  have ha : logLo 59161325 1024 = (183247320055911/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26437 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59219099 1024 = (71589107267/4000000000 : Rat) := hi_bits (certified_bits _ _ 26439 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b582 : blockOK 1024 59219099 59276930 = true := by
  have ha : logLo 59219099 1024 = (183261182999517/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26439 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59276930 1024 = (2863672594927/160000000000 : Rat) := hi_bits (certified_bits _ _ 26440 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b583 : blockOK 1024 59276930 59334817 = true := by
  have ha : logLo 59276930 1024 = (4581702861783/256000000000 : Rat) := lo_bits (certified_bits _ _ 26440 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59334817 1024 = (2863889203421/160000000000 : Rat) := hi_bits (certified_bits _ _ 26442 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b584 : blockOK 1024 59334817 59392761 = true := by
  have ha : logLo 59334817 1024 = (91640988707463/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26442 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59392761 1024 = (715999376917/40000000000 : Rat) := hi_bits (certified_bits _ _ 26443 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b585 : blockOK 1024 59392761 59450761 = true := by
  have ha : logLo 59392761 1024 = (183288908886729/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26443 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59450761 1024 = (572821162383/32000000000 : Rat) := hi_bits (certified_bits _ _ 26444 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b586 : blockOK 1024 59450761 59508818 = true := by
  have ha : logLo 59450761 1024 = (45823960089633/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26444 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59508818 1024 = (2864322420409/160000000000 : Rat) := hi_bits (certified_bits _ _ 26446 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b587 : blockOK 1024 59508818 59566932 = true := by
  have ha : logLo 59508818 1024 = (91654851651069/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26446 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59566932 1024 = (179026920291/10000000000 : Rat) := hi_bits (certified_bits _ _ 26447 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b588 : blockOK 1024 59566932 59625102 = true := by
  have ha : logLo 59566932 1024 = (183316634773941/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26447 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 59625102 1024 = (57292946663/3200000000 : Rat) := hi_bits (certified_bits _ _ 26449 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=640) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N640
