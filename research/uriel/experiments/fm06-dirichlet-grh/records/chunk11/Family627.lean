import SieveBridge
import C11Sum627
namespace FM06.C11.N627
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
def base : BD := ⟨627, (26256309/1048576 : Rat), (13128155/524288 : Rat), (13190590841109/2048000000000 : Rat), (257655803613/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (5501674057544366279694969396170110765840603137849438812943123474620701578688053243935286174130659303733973173324266900672634305557524927774697272025110050281239394646248427999814584994597576890375632121426532165024641394178331075149508754170362029259485661896320413934353038907/1130710438659165637982521602660058770762239335665507306405919504694399547985012310465633707958250597664596451753369835027487247186068523079040084586294380871588551528223666927500102027531837368186938349427909780033744423724737162460923381953174883753552054475216800000000000000 : Rat)⟩
def anchor := endpoints base 0 (141770259323/8000000000 : Rat)
theorem core_eq : coreData 627 = base := by
  unfold coreData; simp only [show 627<NP by decide,ite_true,Sum627.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((1496421691501+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
theorem family (q : Nat) (lo : 48955378≤q) (hi : q<49677412) :
    sumDiv q (wList anchor) 0 ≤ 1496421691501 ∨ Ankeny.Checker.checkGen q 627=true := by
  apply Or.inl
  apply (divisor_bound anchor 97641866218 (by omega) (by omega)).trans
  rw [excess_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem b387 : blockOK 1024 48955378 49003185 = true := by
  have ha : logLo 48955378 1024 = (90656719711437/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26158 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49003185 1024 = (35415488769/2000000000 : Rat) := hi_bits (certified_bits _ _ 26159 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b388 : blockOK 1024 49003185 49051039 = true := by
  have ha : logLo 49003185 1024 = (181320370894677/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26159 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49051039 1024 = (2833347405767/160000000000 : Rat) := hi_bits (certified_bits _ _ 26160 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b389 : blockOK 1024 49051039 49098940 = true := by
  have ha : logLo 49051039 1024 = (2266591279581/128000000000 : Rat) := lo_bits (certified_bits _ _ 26160 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49098940 1024 = (2833564014261/160000000000 : Rat) := hi_bits (certified_bits _ _ 26162 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b390 : blockOK 1024 49098940 49146888 = true := by
  have ha : logLo 49098940 1024 = (90670582655043/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26162 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49146888 1024 = (708418079627/40000000000 : Rat) := hi_bits (certified_bits _ _ 26163 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b391 : blockOK 1024 49146888 49194883 = true := by
  have ha : logLo 49146888 1024 = (181348096781889/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26163 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49194883 1024 = (1416944463501/80000000000 : Rat) := hi_bits (certified_bits _ _ 26165 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b392 : blockOK 1024 49194883 49242924 = true := by
  have ha : logLo 49194883 1024 = (36272391945099/2048000000000 : Rat) := lo_bits (certified_bits _ _ 26165 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49242924 1024 = (2833997231249/160000000000 : Rat) := hi_bits (certified_bits _ _ 26166 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b393 : blockOK 1024 49242924 49291012 = true := by
  have ha : logLo 49242924 1024 = (90684445598649/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26166 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49291012 1024 = (2834213839743/160000000000 : Rat) := hi_bits (certified_bits _ _ 26168 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b394 : blockOK 1024 49291012 49339147 = true := by
  have ha : logLo 49291012 1024 = (22672844267613/1280000000000 : Rat) := lo_bits (certified_bits _ _ 26168 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49339147 1024 = (283432214399/16000000000 : Rat) := hi_bits (certified_bits _ _ 26169 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b395 : blockOK 1024 49339147 49387329 = true := by
  have ha : logLo 49339147 1024 = (181389685612707/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26169 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49387329 1024 = (708634688121/40000000000 : Rat) := hi_bits (certified_bits _ _ 26171 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b396 : blockOK 1024 49387329 49435558 = true := by
  have ha : logLo 49387329 1024 = (181403548556313/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26171 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49435558 1024 = (2834647056731/160000000000 : Rat) := hi_bits (certified_bits _ _ 26172 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b397 : blockOK 1024 49435558 49483834 = true := by
  have ha : logLo 49435558 1024 = (45352620007029/2560000000000 : Rat) := lo_bits (certified_bits _ _ 26172 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49483834 1024 = (1417377680489/80000000000 : Rat) := hi_bits (certified_bits _ _ 26173 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b398 : blockOK 1024 49483834 49532158 = true := by
  have ha : logLo 49483834 1024 = (181417411499919/10240000000000 : Rat) := lo_bits (certified_bits _ _ 26173 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49532158 1024 = (44296437023/2500000000 : Rat) := hi_bits (certified_bits _ _ 26175 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b399 : blockOK 1024 49532158 49580529 = true := by
  have ha : logLo 49532158 1024 = (7257250977741/409600000000 : Rat) := lo_bits (certified_bits _ _ 26175 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49580529 1024 = (2835080273719/160000000000 : Rat) := hi_bits (certified_bits _ _ 26176 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b400 : blockOK 1024 49580529 49628947 = true := by
  have ha : logLo 49580529 1024 = (2834971967427/160000000000 : Rat) := lo_bits (certified_bits _ _ 26176 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49628947 1024 = (2835296882213/160000000000 : Rat) := hi_bits (certified_bits _ _ 26178 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
theorem b401 : blockOK 1024 49628947 49677412 = true := by
  have ha : logLo 49628947 1024 = (90726034429467/5120000000000 : Rat) := lo_bits (certified_bits _ _ 26178 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hb : logHi 49677412 1024 = (141770259323/8000000000 : Rat) := hi_bits (certified_bits _ _ 26179 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hd := mkBD_endpoints (x:=627) ha hb (by decide +kernel); rw [core_eq] at hd
  exact accepted_by anchor hd (by decide +kernel) (by decide +kernel) (by decide) side (by decide +kernel)
    (by decide +kernel) (by decide) weights_ok positiveK room (fun q lo hi => family q (by omega) (by omega))
end FM06.C11.N627
