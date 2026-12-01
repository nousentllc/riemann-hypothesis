import Family603
import Family610
import PrimeTable
namespace FM06.C11
open W03Uniform LLS.Check FM06.Dyadic FM06.Dyadic.Arithmetic
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000
theorem control35225190 : let d := mkBD 1024 35198253 35232626;
    unifOK d = false ∧ (Bq d*(SC : Rat)).floor.toNat = 1449110093871 ∧ sumDiv 35225190 (wList d) 0 = 1458759515401 ∧ 1449110093871 ≤ 1458759515401 := by
  dsimp only
  have la : logLo 35198253 1024 = (17793088118301/1024000000000 : Rat) := lo_bits (certified_bits _ _ 25670 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have lb : logHi 35232626 1024 = (2780494933231/160000000000 : Rat) := hi_bits (certified_bits _ _ 25672 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=603) la lb (by decide +kernel); rw [N603.core_eq] at hd
  rw [hd]
  refine ⟨?_,by decide +kernel,?_,by decide⟩
  · rw [test_eq]
    change (_ && decide (0 < FM06.Dyadic.margin _)) = false
    rw [margin_tab]
    have neg : ¬ 0 < marginTab (endpoints N603.base (17793088118301/1024000000000 : Rat) (2780494933231/160000000000 : Rat)) := by decide +kernel
    simp only [neg,decide_false,Bool.and_false]
  · change sumDiv 35225190 (wList N603.anchor) 0 = _
    rw [N603.wt]; decide +kernel
#print axioms control35225190
theorem control38798760 : let d := mkBD 1024 38769257 38807117;
    unifOK d = false ∧ (Bq d*(SC : Rat)).floor.toNat = 1463622579824 ∧ sumDiv 38798760 (wList d) 0 = 1472978642775 ∧ 1463622579824 ≤ 1472978642775 := by
  dsimp only
  have la : logLo 38769257 1024 = (178922081650839/10240000000000 : Rat) := lo_bits (certified_bits _ _ 25813 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have lb : logHi 38807117 1024 = (559174827261/32000000000 : Rat) := hi_bits (certified_bits _ _ 25814 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=610) la lb (by decide +kernel); rw [N610.core_eq] at hd
  rw [hd]
  refine ⟨?_,by decide +kernel,?_,by decide⟩
  · rw [test_eq]
    change (_ && decide (0 < FM06.Dyadic.margin _)) = false
    rw [margin_tab]
    have neg : ¬ 0 < marginTab (endpoints N610.base (178922081650839/10240000000000 : Rat) (559174827261/32000000000 : Rat)) := by decide +kernel
    simp only [neg,decide_false,Bool.and_false]
  · change sumDiv 38798760 (wList N610.anchor) 0 = _
    rw [N610.wt]; decide +kernel
#print axioms control38798760
end FM06.C11
