import SieveBridge
import C11Sum620
namespace FM06.C11.N620
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨620, (26109331/1048576 : Rat), (6527333/262144 : Rat), (32917559592447/5120000000000 : Rat), (1028782042253/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (17564544486311987485881138852552267950864053746860008675221238340960957308920099953823095754502464708179507634817975331158931505354909003846620886837437261816283986663214580266555577542725121142450454344745758334139057479354388741693038482168369627306154270689461624158271151687/3618273403709330041544069128512188066439165874129623380498942415022078553552039393490027865466401912526708645610783472087959190995419273852928270676142018789083364890315734168000326488101879578198202718169311296107982155919158919874954822250159628011366574320693760000000000000 : Rat)⟩
def anchor := endpoints base 0 (2819484462151/160000000000 : Rat)
theorem core_eq : coreData 620 = base := by
  unfold coreData; simp only [show 620<NP by decide,ite_true,Sum620.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1482659781968+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 44359443≤q) (hi : q<44969777) :
    sumDiv q (wList anchor) 0 ≤ 1482659781968 ∨ Ankeny.Checker.checkGen q 620=true := by
  apply Or.inl
  apply (divisor_bound anchor 97194874385 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b286 : blockOK 1024 44359443 44402762 = true := by
  have ha : logLo 44359443 1024 = (45075361134909/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26012 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44402762 1024 = (1408713340729/80000000000 : Rat) := hi_bits (certified_bits _ _ 26013 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b287 : blockOK 1024 44402762 44446124 = true := by
  have ha : logLo 44402762 1024 = (180308376011439/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26013 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44446124 1024 = (88051352811/5000000000 : Rat) := hi_bits (certified_bits _ _ 26015 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b288 : blockOK 1024 44446124 44489528 = true := by
  have ha : logLo 44446124 1024 = (36064447791009/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26015 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44489528 1024 = (2817751594199/160000000000 : Rat) := hi_bits (certified_bits _ _ 26016 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b289 : blockOK 1024 44489528 44532974 = true := by
  have ha : logLo 44489528 1024 = (5635286575839/320000000000 : Rat) := lo_bits (certified_bits _ _ 26016 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44532974 1024 = (2817968202693/160000000000 : Rat) := hi_bits (certified_bits _ _ 26018 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b290 : blockOK 1024 44532974 44576463 = true := by
  have ha : logLo 44532974 1024 = (90171516685227/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26018 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44576463 1024 = (140903825347/8000000000 : Rat) := hi_bits (certified_bits _ _ 26019 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b291 : blockOK 1024 44576463 44619994 = true := by
  have ha : logLo 44576463 1024 = (180349964842257/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26019 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44619994 1024 = (1409146557717/80000000000 : Rat) := hi_bits (certified_bits _ _ 26021 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b292 : blockOK 1024 44619994 44663568 = true := by
  have ha : logLo 44619994 1024 = (180363827785863/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26021 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44663568 1024 = (2818401419681/160000000000 : Rat) := hi_bits (certified_bits _ _ 26022 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b293 : blockOK 1024 44663568 44707184 = true := by
  have ha : logLo 44663568 1024 = (90185379628833/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26022 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44707184 1024 = (352313715491/20000000000 : Rat) := hi_bits (certified_bits _ _ 26023 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b294 : blockOK 1024 44707184 44750843 = true := by
  have ha : logLo 44707184 1024 = (180377690729469/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26023 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44750843 1024 = (1409363166211/80000000000 : Rat) := hi_bits (certified_bits _ _ 26025 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b295 : blockOK 1024 44750843 44794544 = true := by
  have ha : logLo 44750843 1024 = (7215662146923/409600000000 : Rat) := lo_bits (certified_bits _ _ 26025 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44794544 1024 = (2818834636669/160000000000 : Rat) := hi_bits (certified_bits _ _ 26026 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b296 : blockOK 1024 44794544 44838288 = true := by
  have ha : logLo 44794544 1024 = (90199242572439/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26026 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44838288 1024 = (2819051245163/160000000000 : Rat) := hi_bits (certified_bits _ _ 26028 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b297 : blockOK 1024 44838288 44882075 = true := by
  have ha : logLo 44838288 1024 = (45103087022121/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26028 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44882075 1024 = (281915954941/16000000000 : Rat) := hi_bits (certified_bits _ _ 26029 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b298 : blockOK 1024 44882075 44925905 = true := by
  have ha : logLo 44882075 1024 = (180419279560287/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26029 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44925905 1024 = (176211009869/10000000000 : Rat) := hi_bits (certified_bits _ _ 26031 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b299 : blockOK 1024 44925905 44969777 = true := by
  have ha : logLo 44925905 1024 = (180433142503893/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26031 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 44969777 1024 = (2819484462151/160000000000 : Rat) := hi_bits (certified_bits _ _ 26032 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=620) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N620
