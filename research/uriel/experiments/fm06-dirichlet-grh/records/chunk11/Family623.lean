import SieveBridge
import C11Sum623
namespace FM06.C11.N623
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨623, (26172423/1048576 : Rat), (3271553/131072 : Rat), (13176727897503/2048000000000 : Rat), (514770085991/80000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (4395533760840475378716887123732416462410580497856345696246329284716014316142138924585349630410753513893782024785601175502568546947288821893548465957682765463033844511684923415694061088397943458962130379695582705075567455007113605109954631444418330218568903747261425910509457503/904568350927332510386017282128047016609791468532405845124735603755519638388009848372506966366600478131677161402695868021989797748854818463232067669035504697270841222578933542000081622025469894549550679542327824026995538979789729968738705562539907002841643580173440000000000000 : Rat)⟩
def anchor := endpoints base 0 (2826415933959/160000000000 : Rat)
theorem core_eq : coreData 623 = base := by
  unfold coreData; simp only [show 623<NP by decide,ite_true,Sum623.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1488485716004+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 46260886≤q) (hi : q<46943179) :
    sumDiv q (wList anchor) 0 ≤ 1488485716004 ∨ Ankeny.Checker.checkGen q 623=true := by
  apply Or.inl
  apply (divisor_bound anchor 97382231049 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b329 : blockOK 1024 46260886 46306062 = true := by
  have ha : logLo 46260886 1024 = (90365597895711/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26074 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46306062 1024 = (706035386193/40000000000 : Rat) := hi_bits (certified_bits _ _ 26075 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b330 : blockOK 1024 46306062 46351282 = true := by
  have ha : logLo 46306062 1024 = (7229525090529/409600000000 : Rat) := lo_bits (certified_bits _ _ 26075 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46351282 1024 = (1412179076633/80000000000 : Rat) := hi_bits (certified_bits _ _ 26077 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b331 : blockOK 1024 46351282 46396546 = true := by
  have ha : logLo 46351282 1024 = (180751990206831/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26077 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46396546 1024 = (2824466457513/160000000000 : Rat) := hi_bits (certified_bits _ _ 26078 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b332 : blockOK 1024 46396546 46441855 = true := by
  have ha : logLo 46396546 1024 = (90379460839317/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26078 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46441855 1024 = (2824683066007/160000000000 : Rat) := hi_bits (certified_bits _ _ 26080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b333 : blockOK 1024 46441855 46487208 = true := by
  have ha : logLo 46441855 1024 = (1129829903889/64000000000 : Rat) := lo_bits (certified_bits _ _ 26080 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46487208 1024 = (1412395685127/80000000000 : Rat) := hi_bits (certified_bits _ _ 26081 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b334 : blockOK 1024 46487208 46532605 = true := by
  have ha : logLo 46487208 1024 = (180779716094043/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26081 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46532605 1024 = (706251994687/40000000000 : Rat) := hi_bits (certified_bits _ _ 26083 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b335 : blockOK 1024 46532605 46578046 = true := by
  have ha : logLo 46532605 1024 = (180793579037649/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26083 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46578046 1024 = (565023256599/32000000000 : Rat) := hi_bits (certified_bits _ _ 26084 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b336 : blockOK 1024 46578046 46623532 = true := by
  have ha : logLo 46578046 1024 = (45200127627363/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26084 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46623532 1024 = (1412612293621/80000000000 : Rat) := hi_bits (certified_bits _ _ 26085 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b337 : blockOK 1024 46623532 46669062 = true := by
  have ha : logLo 46623532 1024 = (36161488396251/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26085 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46669062 1024 = (353180149467/20000000000 : Rat) := hi_bits (certified_bits _ _ 26087 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b338 : blockOK 1024 46669062 46714637 = true := by
  have ha : logLo 46669062 1024 = (180821304924861/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26087 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46714637 1024 = (2825549499983/160000000000 : Rat) := hi_bits (certified_bits _ _ 26088 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b339 : blockOK 1024 46714637 46760256 = true := by
  have ha : logLo 46714637 1024 = (22603529549583/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26088 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46760256 1024 = (2825766108477/160000000000 : Rat) := hi_bits (certified_bits _ _ 26090 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b340 : blockOK 1024 46760256 46805920 = true := by
  have ha : logLo 46760256 1024 = (18084209934027/1024000000000 : Rat) := lo_bits (certified_bits _ _ 26090 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46805920 1024 = (706468603181/40000000000 : Rat) := hi_bits (certified_bits _ _ 26091 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b341 : blockOK 1024 46805920 46851628 = true := by
  have ha : logLo 46805920 1024 = (180849030812073/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26091 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46851628 1024 = (1413045510609/80000000000 : Rat) := hi_bits (certified_bits _ _ 26093 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b342 : blockOK 1024 46851628 46897381 = true := by
  have ha : logLo 46851628 1024 = (180862893755679/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26093 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46897381 1024 = (565239865093/32000000000 : Rat) := hi_bits (certified_bits _ _ 26094 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b343 : blockOK 1024 46897381 46943179 = true := by
  have ha : logLo 46897381 1024 = (90434912613741/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26094 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 46943179 1024 = (2826415933959/160000000000 : Rat) := hi_bits (certified_bits _ _ 26096 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=623) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N623
