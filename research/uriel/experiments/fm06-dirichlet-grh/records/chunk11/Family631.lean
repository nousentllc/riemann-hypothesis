import SieveBridge
import C11Sum631
namespace FM06.C11.N631
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨631, (3292491/131072 : Rat), (26339929/1048576 : Rat), (16503834362943/2560000000000 : Rat), (41263918107/6400000000 : Rat), (0/1 : Rat), (0/1 : Rat), (6952166347379631470745890958166499675023846355763065223477477451202266290661903363020872562356651740241401010689933231945063162372770629945159476460836903734185286345349891873211183329484740394080802564339022266943892918653384221391340687393621097130961207955647000184081293870009/1426956573587867035133942262556994168701946041609870220684270414924332229557085535807629739443312254252720722112752731804688905948818476125748586747903508659944752028618267662505128758745178758651916196978022142402585462740618299025685308024906703296982692747723601600000000000000 : Rat)⟩
def anchor := endpoints base 0 (355562842901/20000000000 : Rat)
theorem core_eq : coreData 631 = base := by
  unfold coreData; simp only [show 631<NP by decide,ite_true,Sum631.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1504252662515+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 51806811≤q) (hi : q<52570900) :
    sumDiv q (wList anchor) 0 ≤ 1504252662515 ∨ Ankeny.Checker.checkGen q 631=true := by
  apply Or.inl
  apply (divisor_bound anchor 97886378466 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b445 : blockOK 1024 51806811 51857403 = true := by
  have ha : logLo 51806811 1024 = (181888751582523/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26241 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51857403 1024 = (710584164567/40000000000 : Rat) := hi_bits (certified_bits _ _ 26243 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b446 : blockOK 1024 51857403 51908044 = true := by
  have ha : logLo 51857403 1024 = (181902614526129/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26243 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51908044 1024 = (568488992503/32000000000 : Rat) := hi_bits (certified_bits _ _ 26244 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b447 : blockOK 1024 51908044 51958735 = true := by
  have ha : logLo 51908044 1024 = (45477386499483/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26244 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51958735 1024 = (2842661571009/160000000000 : Rat) := hi_bits (certified_bits _ _ 26246 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b448 : blockOK 1024 51958735 52009475 = true := by
  have ha : logLo 51958735 1024 = (90961704470769/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26246 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52009475 1024 = (355346234407/20000000000 : Rat) := hi_bits (certified_bits _ _ 26247 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b449 : blockOK 1024 52009475 52060265 = true := by
  have ha : logLo 52009475 1024 = (181930340413341/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26247 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52060265 1024 = (2842878179503/160000000000 : Rat) := hi_bits (certified_bits _ _ 26248 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b450 : blockOK 1024 52060265 52111105 = true := by
  have ha : logLo 52060265 1024 = (22742158985643/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26248 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52111105 1024 = (2843094787997/160000000000 : Rat) := hi_bits (certified_bits _ _ 26250 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b451 : blockOK 1024 52111105 52161994 = true := by
  have ha : logLo 52111105 1024 = (145560907863/8192000000 : Rat) := lo_bits (certified_bits _ _ 26250 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52161994 1024 = (710800773061/40000000000 : Rat) := hi_bits (certified_bits _ _ 26251 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b452 : blockOK 1024 52161994 52212933 = true := by
  have ha : logLo 52161994 1024 = (181958066300553/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26251 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52212933 1024 = (1421709850369/80000000000 : Rat) := hi_bits (certified_bits _ _ 26253 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b453 : blockOK 1024 52212933 52263922 = true := by
  have ha : logLo 52212933 1024 = (181971929244159/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26253 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52263922 1024 = (568705600997/32000000000 : Rat) := hi_bits (certified_bits _ _ 26254 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b454 : blockOK 1024 52263922 52314960 = true := by
  have ha : logLo 52263922 1024 = (90989430357981/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26254 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52314960 1024 = (2843744613479/160000000000 : Rat) := hi_bits (certified_bits _ _ 26256 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b455 : blockOK 1024 52314960 52366048 = true := by
  have ha : logLo 52314960 1024 = (11374545228723/640000000000 : Rat) := lo_bits (certified_bits _ _ 26256 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52366048 1024 = (1421926458863/80000000000 : Rat) := hi_bits (certified_bits _ _ 26257 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b456 : blockOK 1024 52366048 52417186 = true := by
  have ha : logLo 52366048 1024 = (181999655131371/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26257 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52417186 1024 = (2843961221973/160000000000 : Rat) := hi_bits (certified_bits _ _ 26258 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b457 : blockOK 1024 52417186 52468374 = true := by
  have ha : logLo 52417186 1024 = (91003293301587/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26258 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52468374 1024 = (2844177830467/160000000000 : Rat) := hi_bits (certified_bits _ _ 26260 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b458 : blockOK 1024 52468374 52519612 = true := by
  have ha : logLo 52468374 1024 = (9101022477339/512000000000 : Rat) := lo_bits (certified_bits _ _ 26260 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52519612 1024 = (1422143067357/80000000000 : Rat) := hi_bits (certified_bits _ _ 26261 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b459 : blockOK 1024 52519612 52570900 = true := by
  have ha : logLo 52519612 1024 = (182027381018583/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26261 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 52570900 1024 = (355562842901/20000000000 : Rat) := hi_bits (certified_bits _ _ 26263 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=631) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N631
