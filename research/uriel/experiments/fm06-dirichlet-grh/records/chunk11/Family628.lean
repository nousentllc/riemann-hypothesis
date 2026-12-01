import SieveBridge
import C11Sum628
namespace FM06.C11.N628
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨628, (26277239/1048576 : Rat), (3284655/131072 : Rat), (65966817149151/10240000000000 : Rat), (515419911473/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (176111236636060747865976852398461505580357932231545567119551006132008570889722036093665090123797401534322344514240925555894989935542544001487710916046502629886674452258194127442762115153890602902381723599653734215073846137275577873272564462309064020414944382226779601306480421899/36182734037093300415440691285121880664391658741296233804989424150220785535520393934900278654664019125267086456107834720879591909954192738529282706761420187890833648903157341680003264881018795781982027181693112961079821559191589198749548222501596280113665743206937600000000000000 : Rat)⟩
def anchor := endpoints base 0 (1418893939947/80000000000 : Rat)
theorem core_eq : coreData 628 = base := by
  unfold coreData; simp only [show 628<NP by decide,ite_true,Sum628.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1498292901592+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 49677412≤q) (hi : q<50410096) :
    sumDiv q (wList anchor) 0 ≤ 1498292901592 ∨ Ankeny.Checker.checkGen q 628=true := by
  apply Or.inl
  apply (divisor_bound anchor 97699269325 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b402 : blockOK 1024 49677412 49725925 = true := by
  have ha : logLo 49677412 1024 = (181459000330737/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26179 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49725925 1024 = (1417810897477/80000000000 : Rat) := hi_bits (certified_bits _ _ 26181 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b403 : blockOK 1024 49725925 49774485 = true := by
  have ha : logLo 49725925 1024 = (181472863274343/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26181 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49774485 1024 = (2835730099201/160000000000 : Rat) := hi_bits (certified_bits _ _ 26182 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b404 : blockOK 1024 49774485 49823092 = true := by
  have ha : logLo 49774485 1024 = (90739897373073/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26182 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49823092 1024 = (354479800431/20000000000 : Rat) := hi_bits (certified_bits _ _ 26183 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b405 : blockOK 1024 49823092 49871747 = true := by
  have ha : logLo 49823092 1024 = (181486726217949/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26183 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49871747 1024 = (1418027505971/80000000000 : Rat) := hi_bits (certified_bits _ _ 26185 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b406 : blockOK 1024 49871747 49920449 = true := by
  have ha : logLo 49871747 1024 = (36300117832311/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26185 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49920449 1024 = (2836163316189/160000000000 : Rat) := hi_bits (certified_bits _ _ 26186 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b407 : blockOK 1024 49920449 49969199 = true := by
  have ha : logLo 49920449 1024 = (90753760316679/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26186 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49969199 1024 = (2836379924683/160000000000 : Rat) := hi_bits (certified_bits _ _ 26188 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b408 : blockOK 1024 49969199 50017997 = true := by
  have ha : logLo 49969199 1024 = (45380345894241/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26188 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50017997 1024 = (283648822893/16000000000 : Rat) := hi_bits (certified_bits _ _ 26189 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b409 : blockOK 1024 50017997 50066842 = true := by
  have ha : logLo 50017997 1024 = (181528315048767/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26189 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50066842 1024 = (177294052339/10000000000 : Rat) := hi_bits (certified_bits _ _ 26191 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b410 : blockOK 1024 50066842 50115735 = true := by
  have ha : logLo 50066842 1024 = (181542177992373/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26191 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50115735 1024 = (2836813141671/160000000000 : Rat) := hi_bits (certified_bits _ _ 26192 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b411 : blockOK 1024 50115735 50164676 = true := by
  have ha : logLo 50115735 1024 = (11346819341511/640000000000 : Rat) := lo_bits (certified_bits _ _ 26192 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50164676 1024 = (567405950033/32000000000 : Rat) := hi_bits (certified_bits _ _ 26194 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b412 : blockOK 1024 50164676 50213664 = true := by
  have ha : logLo 50164676 1024 = (90781486203891/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26194 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50213664 1024 = (709284513603/40000000000 : Rat) := hi_bits (certified_bits _ _ 26195 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b413 : blockOK 1024 50213664 50262700 = true := by
  have ha : logLo 50213664 1024 = (36313980775917/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26195 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50262700 1024 = (2837246358659/160000000000 : Rat) := hi_bits (certified_bits _ _ 26196 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b414 : blockOK 1024 50262700 50311784 = true := by
  have ha : logLo 50262700 1024 = (45394208837847/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26196 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50311784 1024 = (2837462967153/160000000000 : Rat) := hi_bits (certified_bits _ _ 26198 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b415 : blockOK 1024 50311784 50360916 = true := by
  have ha : logLo 50311784 1024 = (90795349147497/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26198 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50360916 1024 = (14187856357/800000000 : Rat) := hi_bits (certified_bits _ _ 26199 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b416 : blockOK 1024 50360916 50410096 = true := by
  have ha : logLo 50360916 1024 = (181597629766797/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26199 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50410096 1024 = (1418893939947/80000000000 : Rat) := hi_bits (certified_bits _ _ 26201 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=628) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N628
