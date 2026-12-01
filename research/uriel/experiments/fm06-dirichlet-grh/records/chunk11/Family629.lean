import SieveBridge
import C11Sum629
namespace FM06.C11.N629
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨629, (3287269/131072 : Rat), (26298153/1048576 : Rat), (824845144557/128000000000 : Rat), (1031164735687/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (22021090008808055302835266424425784698550020175876409371873059281997815692109256169977299562347374415141181828360197019695622546171553083266502155135651680106294892260326582806007429114006521167904364458836078858322405766221003799091931105124411894789119599322150714241271867503/4522841754636662551930086410640235083048957342662029225623678018777598191940049241862534831833002390658385807013479340109948988744274092316160338345177523486354206112894667710000408110127349472747753397711639120134977694898948649843693527812699535014208217900867200000000000000 : Rat)⟩
def anchor := endpoints base 0 (2839845660587/160000000000 : Rat)
theorem core_eq : coreData 629 = base := by
  unfold coreData; simp only [show 629<NP by decide,ite_true,Sum629.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1500423655804+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 50410096≤q) (hi : q<51053824) :
    sumDiv q (wList anchor) 0 ≤ 1500423655804 ∨ Ankeny.Checker.checkGen q 629=true := by
  apply Or.inl
  apply (divisor_bound anchor 97771631186 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b417 : blockOK 1024 50410096 50459324 = true := by
  have ha : logLo 50410096 1024 = (181611492710403/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26201 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50459324 1024 = (2837896184141/160000000000 : Rat) := hi_bits (certified_bits _ _ 26202 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b418 : blockOK 1024 50459324 50508600 = true := by
  have ha : logLo 50459324 1024 = (90809212091103/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26202 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50508600 1024 = (567622558527/32000000000 : Rat) := hi_bits (certified_bits _ _ 26204 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b419 : blockOK 1024 50508600 50557924 = true := by
  have ha : logLo 50508600 1024 = (45408071781453/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26204 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50557924 1024 = (1419110548441/80000000000 : Rat) := hi_bits (certified_bits _ _ 26205 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b420 : blockOK 1024 50557924 50607296 = true := by
  have ha : logLo 50557924 1024 = (36327843719523/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26205 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50607296 1024 = (88701178293/5000000000 : Rat) := hi_bits (certified_bits _ _ 26207 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b421 : blockOK 1024 50607296 50656717 = true := by
  have ha : logLo 50607296 1024 = (181653081541221/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26207 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50656717 1024 = (2838546009623/160000000000 : Rat) := hi_bits (certified_bits _ _ 26208 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b422 : blockOK 1024 50656717 50706186 = true := by
  have ha : logLo 50656717 1024 = (5676875406657/320000000000 : Rat) := lo_bits (certified_bits _ _ 26208 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50706186 1024 = (283865431387/16000000000 : Rat) := hi_bits (certified_bits _ _ 26209 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b423 : blockOK 1024 50706186 50755703 = true := by
  have ha : logLo 50706186 1024 = (181666944484827/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26209 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50755703 1024 = (709717730591/40000000000 : Rat) := hi_bits (certified_bits _ _ 26211 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b424 : blockOK 1024 50755703 50805269 = true := by
  have ha : logLo 50755703 1024 = (181680807428433/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26211 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50805269 1024 = (2838979226611/160000000000 : Rat) := hi_bits (certified_bits _ _ 26212 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b425 : blockOK 1024 50805269 50854883 = true := by
  have ha : logLo 50805269 1024 = (45421934725059/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26212 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50854883 1024 = (567839167021/32000000000 : Rat) := hi_bits (certified_bits _ _ 26214 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b426 : blockOK 1024 50854883 50904545 = true := by
  have ha : logLo 50854883 1024 = (90850800921921/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26214 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50904545 1024 = (354913017419/20000000000 : Rat) := hi_bits (certified_bits _ _ 26215 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b427 : blockOK 1024 50904545 50954256 = true := by
  have ha : logLo 50904545 1024 = (36341706663129/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26215 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 50954256 1024 = (1419760373923/80000000000 : Rat) := hi_bits (certified_bits _ _ 26217 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b428 : blockOK 1024 50954256 51004016 = true := by
  have ha : logLo 50954256 1024 = (181722396259251/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26217 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51004016 1024 = (2839629052093/160000000000 : Rat) := hi_bits (certified_bits _ _ 26218 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b429 : blockOK 1024 51004016 51053824 = true := by
  have ha : logLo 51004016 1024 = (90864663865527/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26218 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 51053824 1024 = (2839845660587/160000000000 : Rat) := hi_bits (certified_bits _ _ 26220 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=629) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N629
