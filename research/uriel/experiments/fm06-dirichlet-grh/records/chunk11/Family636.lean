import SieveBridge
import C11Sum636
namespace FM06.C11.N636
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨636, (1652755/65536 : Rat), (26444081/1048576 : Rat), (1032789298647/160000000000 : Rat), (1032897603639/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (111415006759434741997899987893249477145279273241602289306236530482739376224502285989543099581428580156637746656429812439505044132048426269587480212180636233664810702162136827492227121228464420699805628988396446667298154646411759412903023730847659591098154818056950366395131217892019/22831305177405872562143076200911906699231136665757923530948326638789315672913368572922075831092996068043531553804043708875022495181095618011977387966456138559116032457892282600082060139922860138430659151648354278441367403849892784410964928398507252751723083963577625600000000000000 : Rat)⟩
def anchor := endpoints base 0 (11155337441/625000000 : Rat)
theorem core_eq : coreData 636 = base := by
  unfold coreData; simp only [show 636<NP by decide,ite_true,Sum636.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1514066537509+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 55578644≤q) (hi : q<56398367) :
    sumDiv q (wList anchor) 0 ≤ 1514066537509 ∨ Ankeny.Checker.checkGen q 636=true := by
  apply Or.inl
  apply (divisor_bound anchor 98203025963 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b517 : blockOK 1024 55578644 55632920 = true := by
  have ha : logLo 55578644 1024 = (36521924930007/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26345 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55632920 1024 = (2853491995709/160000000000 : Rat) := hi_bits (certified_bits _ _ 26346 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b518 : blockOK 1024 55632920 55687249 = true := by
  have ha : logLo 55632920 1024 = (91308278060919/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26346 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55687249 1024 = (2853708604203/160000000000 : Rat) := hi_bits (certified_bits _ _ 26348 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b519 : blockOK 1024 55687249 55741631 = true := by
  have ha : logLo 55687249 1024 = (45657604766361/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26348 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55741631 1024 = (57076338169/3200000000 : Rat) := hi_bits (certified_bits _ _ 26349 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b520 : blockOK 1024 55741631 55796066 = true := by
  have ha : logLo 55741631 1024 = (182637350537247/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26349 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55796066 1024 = (178377094809/10000000000 : Rat) := hi_bits (certified_bits _ _ 26351 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b521 : blockOK 1024 55796066 55850554 = true := by
  have ha : logLo 55796066 1024 = (182651213480853/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26351 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55850554 1024 = (2854141821191/160000000000 : Rat) := hi_bits (certified_bits _ _ 26352 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b522 : blockOK 1024 55850554 55905095 = true := by
  have ha : logLo 55850554 1024 = (11416134059541/640000000000 : Rat) := lo_bits (certified_bits _ _ 26352 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55905095 1024 = (570871685937/32000000000 : Rat) := hi_bits (certified_bits _ _ 26354 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b523 : blockOK 1024 55905095 55959689 = true := by
  have ha : logLo 55905095 1024 = (91336003948131/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26354 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 55959689 1024 = (713616683483/40000000000 : Rat) := hi_bits (certified_bits _ _ 26355 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b524 : blockOK 1024 55959689 56014337 = true := by
  have ha : logLo 55959689 1024 = (36535787873613/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26355 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56014337 1024 = (1427341671213/80000000000 : Rat) := hi_bits (certified_bits _ _ 26357 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b525 : blockOK 1024 56014337 56069038 = true := by
  have ha : logLo 56014337 1024 = (182692802311671/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26357 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56069038 1024 = (2854791646673/160000000000 : Rat) := hi_bits (certified_bits _ _ 26358 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b526 : blockOK 1024 56069038 56123792 = true := by
  have ha : logLo 56069038 1024 = (91349866891737/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26358 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56123792 1024 = (71372498773/4000000000 : Rat) := hi_bits (certified_bits _ _ 26359 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b527 : blockOK 1024 56123792 56178600 = true := by
  have ha : logLo 56123792 1024 = (182706665255277/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26359 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56178600 1024 = (1427558279707/80000000000 : Rat) := hi_bits (certified_bits _ _ 26361 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b528 : blockOK 1024 56178600 56233461 = true := by
  have ha : logLo 56178600 1024 = (182720528198883/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26361 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56233461 1024 = (2855224863661/160000000000 : Rat) := hi_bits (certified_bits _ _ 26362 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b529 : blockOK 1024 56233461 56288376 = true := by
  have ha : logLo 56233461 1024 = (91363729835343/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26362 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56288376 1024 = (571088294431/32000000000 : Rat) := hi_bits (certified_bits _ _ 26364 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b530 : blockOK 1024 56288376 56343345 = true := by
  have ha : logLo 56288376 1024 = (45685330653573/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26364 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56343345 1024 = (1427774888201/80000000000 : Rat) := hi_bits (certified_bits _ _ 26365 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b531 : blockOK 1024 56343345 56398367 = true := by
  have ha : logLo 56343345 1024 = (36549650817219/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26365 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 56398367 1024 = (11155337441/625000000 : Rat) := hi_bits (certified_bits _ _ 26367 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=636) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N636
