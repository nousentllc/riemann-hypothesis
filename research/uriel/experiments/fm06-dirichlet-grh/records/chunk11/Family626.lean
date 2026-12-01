import SieveBridge
import C11Sum626
namespace FM06.C11.N626
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨626, (26235363/1048576 : Rat), (6558841/262144 : Rat), (8241519973767/1280000000000 : Rat), (1030298301711/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (87997859403909089785755805609648865261331422742980562727399063050062404497483036665985213257005054613963612734994313850710395953587574016620423064334195244502190792609034350433310749478089669995445402035160812804346992405254797507335716297937855675162983680940198067681508818137/18091367018546650207720345642560940332195829370648116902494712075110392767760196967450139327332009562633543228053917360439795954977096369264641353380710093945416824451578670840001632440509397890991013590846556480539910779595794599374774111250798140056832871603468800000000000000 : Rat)⟩
def anchor := endpoints base 0 (2833130797273/160000000000 : Rat)
theorem core_eq : coreData 626 = base := by
  unfold coreData; simp only [show 626<NP by decide,ite_true,Sum626.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1494488059894+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 48290949≤q) (hi : q<48955378) :
    sumDiv q (wList anchor) 0 ≤ 1494488059894 ∨ Ankeny.Checker.checkGen q 626=true := by
  apply Or.inl
  apply (divisor_bound anchor 97569492130 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b373 : blockOK 1024 48290949 48338108 = true := by
  have ha : logLo 48290949 1024 = (181167878515011/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26137 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48338108 1024 = (141553650829/8000000000 : Rat) := hi_bits (certified_bits _ _ 26139 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b374 : blockOK 1024 48338108 48385313 = true := by
  have ha : logLo 48338108 1024 = (181181741458617/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26139 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48385313 1024 = (2831181320827/160000000000 : Rat) := hi_bits (certified_bits _ _ 26140 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b375 : blockOK 1024 48385313 48432564 = true := by
  have ha : logLo 48385313 1024 = (9059433646521/512000000000 : Rat) := lo_bits (certified_bits _ _ 26140 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48432564 1024 = (2831397929321/160000000000 : Rat) := hi_bits (certified_bits _ _ 26142 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b376 : blockOK 1024 48432564 48479861 = true := by
  have ha : logLo 48432564 1024 = (90601267937013/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26142 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48479861 1024 = (88484569799/5000000000 : Rat) := hi_bits (certified_bits _ _ 26143 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b377 : blockOK 1024 48479861 48527204 = true := by
  have ha : logLo 48479861 1024 = (181209467345829/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26143 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48527204 1024 = (1415861421031/80000000000 : Rat) := hi_bits (certified_bits _ _ 26145 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b378 : blockOK 1024 48527204 48574593 = true := by
  have ha : logLo 48527204 1024 = (36244666057887/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26145 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48574593 1024 = (2831831146309/160000000000 : Rat) := hi_bits (certified_bits _ _ 26146 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b379 : blockOK 1024 48574593 48622029 = true := by
  have ha : logLo 48574593 1024 = (90615130880619/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26146 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48622029 1024 = (707984862639/40000000000 : Rat) := hi_bits (certified_bits _ _ 26147 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b380 : blockOK 1024 48622029 48669511 = true := by
  have ha : logLo 48622029 1024 = (181237193233041/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26147 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48669511 1024 = (56643121181/3200000000 : Rat) := hi_bits (certified_bits _ _ 26149 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b381 : blockOK 1024 48669511 48717039 = true := by
  have ha : logLo 48669511 1024 = (181251056176647/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26149 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48717039 1024 = (2832264363297/160000000000 : Rat) := hi_bits (certified_bits _ _ 26150 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b382 : blockOK 1024 48717039 48764614 = true := by
  have ha : logLo 48717039 1024 = (3625159752969/204800000000 : Rat) := lo_bits (certified_bits _ _ 26150 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48764614 1024 = (2832480971791/160000000000 : Rat) := hi_bits (certified_bits _ _ 26152 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b383 : blockOK 1024 48764614 48812235 = true := by
  have ha : logLo 48764614 1024 = (22658981324007/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26152 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48812235 1024 = (1416294638019/80000000000 : Rat) := hi_bits (certified_bits _ _ 26153 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b384 : blockOK 1024 48812235 48859903 = true := by
  have ha : logLo 48812235 1024 = (181278782063859/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26153 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48859903 1024 = (708201471133/40000000000 : Rat) := hi_bits (certified_bits _ _ 26155 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b385 : blockOK 1024 48859903 48907617 = true := by
  have ha : logLo 48859903 1024 = (36258529001493/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26155 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48907617 1024 = (2832914188779/160000000000 : Rat) := hi_bits (certified_bits _ _ 26156 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b386 : blockOK 1024 48907617 48955378 = true := by
  have ha : logLo 48907617 1024 = (45324894119817/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26156 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 48955378 1024 = (2833130797273/160000000000 : Rat) := hi_bits (certified_bits _ _ 26158 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=626) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N626
