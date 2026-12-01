import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card37 : Nat.card (ZMod 37)ˣ = 36 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (37 ^ (0 + 1)) = 36
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 37)]
  decide

private theorem card41 : Nat.card (ZMod 41)ˣ = 40 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (41 ^ (0 + 1)) = 40
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 41)]
  decide

private theorem card43 : Nat.card (ZMod 43)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (43 ^ (0 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 43)]
  decide

private theorem card47 : Nat.card (ZMod 47)ˣ = 46 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (47 ^ (0 + 1)) = 46
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 47)]
  decide

private theorem card49 : Nat.card (ZMod 49)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (1 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

private theorem card59 : Nat.card (ZMod 59)ˣ = 58 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (59 ^ (0 + 1)) = 58
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 59)]
  decide

private theorem card61 : Nat.card (ZMod 61)ˣ = 60 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (61 ^ (0 + 1)) = 60
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 61)]
  decide

private theorem card67 : Nat.card (ZMod 67)ˣ = 66 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (67 ^ (0 + 1)) = 66
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 67)]
  decide

private theorem card71 : Nat.card (ZMod 71)ˣ = 70 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (71 ^ (0 + 1)) = 70
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 71)]
  decide

private theorem card73 : Nat.card (ZMod 73)ˣ = 72 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (73 ^ (0 + 1)) = 72
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 73)]
  decide

private theorem card79 : Nat.card (ZMod 79)ˣ = 78 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (79 ^ (0 + 1)) = 78
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 79)]
  decide

private theorem card81 : Nat.card (ZMod 81)ˣ = 54 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (3 + 1)) = 54
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card83 : Nat.card (ZMod 83)ˣ = 82 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (83 ^ (0 + 1)) = 82
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 83)]
  decide

private theorem card89 : Nat.card (ZMod 89)ˣ = 88 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (89 ^ (0 + 1)) = 88
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 89)]
  decide

private theorem card97 : Nat.card (ZMod 97)ˣ = 96 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (97 ^ (0 + 1)) = 96
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 97)]
  decide

private theorem card101 : Nat.card (ZMod 101)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (101 ^ (0 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 101)]
  decide

private theorem card103 : Nat.card (ZMod 103)ˣ = 102 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (103 ^ (0 + 1)) = 102
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 103)]
  decide

private theorem card121 : Nat.card (ZMod 121)ˣ = 110 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (11 ^ (1 + 1)) = 110
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 11)]
  decide

private theorem card125 : Nat.card (ZMod 125)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (2 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card139 : Nat.card (ZMod 139)ˣ = 138 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (139 ^ (0 + 1)) = 138
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 139)]
  decide

private theorem card149 : Nat.card (ZMod 149)ˣ = 148 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (149 ^ (0 + 1)) = 148
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 149)]
  decide

private theorem card169 : Nat.card (ZMod 169)ˣ = 156 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (1 + 1)) = 156
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

private theorem card193 : Nat.card (ZMod 193)ˣ = 192 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (193 ^ (0 + 1)) = 192
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 193)]
  decide

private theorem card197 : Nat.card (ZMod 197)ˣ = 196 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (197 ^ (0 + 1)) = 196
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 197)]
  decide

private theorem card199 : Nat.card (ZMod 199)ˣ = 198 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (199 ^ (0 + 1)) = 198
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 199)]
  decide

private theorem card343 : Nat.card (ZMod 343)ˣ = 294 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (2 + 1)) = 294
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

theorem reaches_Q5790_N193 : reachesAll 193 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card193]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (2 * (3)))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5790_N193

theorem reaches_Q5808_N121 : reachesAll 121 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5808_N121

theorem reaches_Q5810_N83 : reachesAll 83 [71] = true := by
  apply reaches_of_primitive_tests (a:=71) (by decide) (by decide) (by decide)
  rw [card83]
  intro p hp hd
  have expanded : p ∣ 2 * (41) := hd
  have possible : p = 2 ∨ p = 41 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q5810_N83

theorem reaches_Q5820_N97 : reachesAll 97 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card97]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (2 * (3))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5820_N97

theorem reaches_Q5838_N139 : reachesAll 139 [85] = true := by
  apply reaches_of_primitive_tests (a:=85) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5838_N139

theorem reaches_Q5874_N89 : reachesAll 89 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card89]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (11))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5874_N89

theorem reaches_Q5880_N49 : reachesAll 49 [40] = true := by
  apply reaches_of_primitive_tests (a:=40) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5880_N49

theorem reaches_Q5910_N197 : reachesAll 197 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card197]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5910_N197

theorem reaches_Q5922_N47 : reachesAll 47 [33] = true := by
  apply reaches_of_primitive_tests (a:=33) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q5922_N47

theorem reaches_Q5934_N43 : reachesAll 43 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5934_N43

theorem reaches_Q5964_N71 : reachesAll 71 [53] = true := by
  apply reaches_of_primitive_tests (a:=53) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5964_N71

theorem reaches_Q5970_N199 : reachesAll 199 [192] = true := by
  apply reaches_of_primitive_tests (a:=192) (by decide) (by decide) (by decide)
  rw [card199]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (11))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q5970_N199

theorem reaches_Q6000_N125 : reachesAll 125 [97] = true := by
  apply reaches_of_primitive_tests (a:=97) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6000_N125

theorem reaches_Q6018_N59 : reachesAll 59 [44] = true := by
  apply reaches_of_primitive_tests (a:=44) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q6018_N59

theorem reaches_Q6020_N43 : reachesAll 43 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card43]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6020_N43

theorem reaches_Q6030_N67 : reachesAll 67 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6030_N67

theorem reaches_Q6060_N101 : reachesAll 101 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6060_N101

theorem reaches_Q6084_N169 : reachesAll 169 [37] = true := by
  apply reaches_of_primitive_tests (a:=37) (by decide) (by decide) (by decide)
  rw [card169]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6084_N169

theorem reaches_Q6132_N73 : reachesAll 73 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6132_N73

theorem reaches_Q6150_N41 : reachesAll 41 [28] = true := by
  apply reaches_of_primitive_tests (a:=28) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6150_N41

theorem reaches_Q6156_N81 : reachesAll 81 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6156_N81

theorem reaches_Q6162_N79 : reachesAll 79 [77] = true := by
  apply reaches_of_primitive_tests (a:=77) (by decide) (by decide) (by decide)
  rw [card79]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (13)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6162_N79

theorem reaches_Q6174_N343 : reachesAll 343 [17] = true := by
  apply reaches_of_primitive_tests (a:=17) (by decide) (by decide) (by decide)
  rw [card343]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6174_N343

theorem reaches_Q6180_N103 : reachesAll 103 [62] = true := by
  apply reaches_of_primitive_tests (a:=62) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6180_N103

theorem reaches_Q6204_N47 : reachesAll 47 [39] = true := by
  apply reaches_of_primitive_tests (a:=39) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q6204_N47

theorem reaches_Q6216_N37 : reachesAll 37 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6216_N37

theorem reaches_Q6222_N61 : reachesAll 61 [51] = true := by
  apply reaches_of_primitive_tests (a:=51) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6222_N61

theorem reaches_Q6258_N149 : reachesAll 149 [43] = true := by
  apply reaches_of_primitive_tests (a:=43) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q6258_N149

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After4098
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q5772
def allowed : List Nat := [5, 7, 17, 67, 73, 101]
abbrev gs := gensFor 5772 150 5772
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5772 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 5772 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 5772 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[5, 5], [7, 7], [73]]
theorem level156 : Covers 5772 gs 156 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words156 : List (List Nat) := [[7, 67], [17, 101]]
theorem level5772 : Covers 5772 gs 5772 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=5) (words:=words156)
    level156 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5772 150 = true := check_of_cover (by decide) level5772
end Q5772
namespace Q5790
def allowed : List Nat := [7, 11, 61]
abbrev gs := gensFor 5790 150 5790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 5790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 5790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level5790 : Covers 5790 gs 5790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=193) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5790_N193
theorem fallback : checkGen 5790 150 = true := check_of_cover (by decide) level5790
end Q5790
namespace Q5796
def allowed : List Nat := [5, 11, 13, 37, 73, 97, 101]
abbrev gs := gensFor 5796 150 5796
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5796 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 5796 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 5796 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 5796 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[5, 101], [13, 97]]
theorem level5796 : Covers 5796 gs 5796 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5796 150 = true := check_of_cover (by decide) level5796
end Q5796
namespace Q5808
def allowed : List Nat := [5, 7, 17, 29]
abbrev gs := gensFor 5808 150 5808
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5808 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 5808 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 5808 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[5, 29]]
theorem level5808 : Covers 5808 gs 5808 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5808_N121
theorem fallback : checkGen 5808 150 = true := check_of_cover (by decide) level5808
end Q5808
namespace Q5810
def allowed : List Nat := [3, 11, 31, 71]
abbrev gs := gensFor 5810 150 5810
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5810 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5810 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 5810 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 5810 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71]]
theorem level5810 : Covers 5810 gs 5810 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=83) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5810_N83
theorem fallback : checkGen 5810 150 = true := check_of_cover (by decide) level5810
end Q5810
namespace Q5814
def allowed : List Nat := [5, 7, 37, 59, 83]
abbrev gs := gensFor 5814 150 5814
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5814 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5814 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 5814 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[37]]
theorem level306 : Covers 5814 gs 306 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words306 : List (List Nat) := [[5, 5, 7, 7], [59, 83]]
theorem level5814 : Covers 5814 gs 5814 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words306)
    level306 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5814 150 = true := check_of_cover (by decide) level5814
end Q5814
namespace Q5820
def allowed : List Nat := [7, 13, 17, 43]
abbrev gs := gensFor 5820 150 5820
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5820 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 5820 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 5820 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 5820 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[7, 43]]
theorem level5820 : Covers 5820 gs 5820 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=97) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5820_N97
theorem fallback : checkGen 5820 150 = true := check_of_cover (by decide) level5820
end Q5820
namespace Q5838
def allowed : List Nat := [5, 13, 17, 19]
abbrev gs := gensFor 5838 150 5838
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5838 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5838 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 5838 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 5838 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[5, 17]]
theorem level5838 : Covers 5838 gs 5838 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5838_N139
theorem fallback : checkGen 5838 150 = true := check_of_cover (by decide) level5838
end Q5838
namespace Q5850
def allowed : List Nat := [7, 11, 17, 19, 23, 37, 41, 53, 137]
abbrev gs := gensFor 5850 150 5850
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5850 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5850 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 5850 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level450 : Covers 5850 gs 450 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words450 : List (List Nat) := [[11, 41], [17, 53], [23, 137]]
theorem level5850 : Covers 5850 gs 5850 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words450)
    level450 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5850 150 = true := check_of_cover (by decide) level5850
end Q5850
namespace Q5874
def allowed : List Nat := [5, 7, 17]
abbrev gs := gensFor 5874 150 5874
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5874 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5874 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 5874 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 5874 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[5, 7, 17]]
theorem level5874 : Covers 5874 gs 5874 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=89) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5874_N89
theorem fallback : checkGen 5874 150 = true := check_of_cover (by decide) level5874
end Q5874
namespace Q5880
def allowed : List Nat := [11, 13, 17, 37, 73]
abbrev gs := gensFor 5880 150 5880
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5880 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 5880 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5880 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 5880 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[13, 37]]
theorem level5880 : Covers 5880 gs 5880 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5880_N49
theorem fallback : checkGen 5880 150 = true := check_of_cover (by decide) level5880
end Q5880
namespace Q5910
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 5910 150 5910
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5910 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5910 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 5910 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 5910 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level5910 : Covers 5910 gs 5910 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=197) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5910_N197
theorem fallback : checkGen 5910 150 = true := check_of_cover (by decide) level5910
end Q5910
namespace Q5916
def allowed : List Nat := [5, 7, 13, 37, 41]
abbrev gs := gensFor 5916 150 5916
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5916 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 5916 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 5916 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5], [37]]
theorem level204 : Covers 5916 gs 204 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words204 : List (List Nat) := [[5, 41]]
theorem level5916 : Covers 5916 gs 5916 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=13) (words:=words204)
    level204 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5916 150 = true := check_of_cover (by decide) level5916
end Q5916
namespace Q5922
def allowed : List Nat := [5, 19, 127]
abbrev gs := gensFor 5922 150 5922
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5922 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5922 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 5922 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level126 : Covers 5922 gs 126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words126 : List (List Nat) := [[127]]
theorem level5922 : Covers 5922 gs 5922 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words126)
    level126 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5922_N47
theorem fallback : checkGen 5922 150 = true := check_of_cover (by decide) level5922
end Q5922
namespace Q5928
def allowed : List Nat := [5, 7, 17, 73, 107]
abbrev gs := gensFor 5928 150 5928
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5928 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 5928 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 5928 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [7, 7], [73]]
theorem level312 : Covers 5928 gs 312 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words312 : List (List Nat) := [[5, 5, 5, 5], [5, 7, 107]]
theorem level5928 : Covers 5928 gs 5928 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words312)
    level312 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5928 150 = true := check_of_cover (by decide) level5928
end Q5928
namespace Q5934
def allowed : List Nat := [5, 7, 83]
abbrev gs := gensFor 5934 150 5934
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5934 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5934 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 5934 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level138 : Covers 5934 gs 138 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words138 : List (List Nat) := [[5, 83]]
theorem level5934 : Covers 5934 gs 5934 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words138)
    level138 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5934_N43
theorem fallback : checkGen 5934 150 = true := check_of_cover (by decide) level5934
end Q5934
namespace Q5940
def allowed : List Nat := [7, 13, 17, 23, 31, 37, 47, 73, 109]
abbrev gs := gensFor 5940 150 5940
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5940 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 5940 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level108 : Covers 5940 gs 108 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words108 : List (List Nat) := [[109], [7, 31]]
theorem level540 : Covers 5940 gs 540 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words108)
    level108 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words540 : List (List Nat) := [[23, 47], [37, 73]]
theorem level5940 : Covers 5940 gs 5940 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words540)
    level540 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5940 150 = true := check_of_cover (by decide) level5940
end Q5940
namespace Q5950
def allowed : List Nat := [3, 13, 101]
abbrev gs := gensFor 5950 151 5950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level50 : Covers 5950 gs 50 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=10) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words50 : List (List Nat) := [[101]]
theorem level350 : Covers 5950 gs 350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words50)
    level50 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words350 : List (List Nat) := [[3, 3, 3, 13]]
theorem level5950 : Covers 5950 gs 5950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words350)
    level350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5950 151 = true := check_of_cover (by decide) level5950
end Q5950
namespace Q5964
def allowed : List Nat := [5, 11, 13, 17]
abbrev gs := gensFor 5964 151 5964
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5964 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 5964 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 5964 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 5964 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[5, 17, 13, 13, 13, 13]]
theorem level5964 : Covers 5964 gs 5964 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5964_N71
theorem fallback : checkGen 5964 151 = true := check_of_cover (by decide) level5964
end Q5964
namespace Q5970
def allowed : List Nat := [7, 11, 17, 23]
abbrev gs := gensFor 5970 151 5970
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 5970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 5970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 5970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[17, 23]]
theorem level5970 : Covers 5970 gs 5970 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=199) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q5970_N199
theorem fallback : checkGen 5970 151 = true := check_of_cover (by decide) level5970
end Q5970
namespace Q5980
def allowed : List Nat := [3, 7, 11, 17, 29, 41, 71]
abbrev gs := gensFor 5980 151 5980
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 5980 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 5980 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [17]]
theorem level20 : Covers 5980 gs 20 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words20 : List (List Nat) := [[3, 7], [41]]
theorem level260 : Covers 5980 gs 260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words20)
    level20 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words260 : List (List Nat) := [[3, 3, 29], [11, 71]]
theorem level5980 : Covers 5980 gs 5980 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words260)
    level260 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 5980 151 = true := check_of_cover (by decide) level5980
end Q5980
namespace Q6000
def allowed : List Nat := [7, 11, 17, 97]
abbrev gs := gensFor 6000 151 6000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 6000 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 6000 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97]]
theorem level6000 : Covers 6000 gs 6000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6000_N125
theorem fallback : checkGen 6000 151 = true := check_of_cover (by decide) level6000
end Q6000
namespace Q6006
def allowed : List Nat := [5, 17, 19, 37, 43]
abbrev gs := gensFor 6006 151 6006
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6006 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6006 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6006 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[19]]
theorem level42 : Covers 6006 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43], [5, 17]]
theorem level462 : Covers 6006 gs 462 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words462 : List (List Nat) := [[5, 5, 37]]
theorem level6006 : Covers 6006 gs 6006 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words462)
    level462 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6006 151 = true := check_of_cover (by decide) level6006
end Q6006
namespace Q6018
def allowed : List Nat := [5, 7, 103]
abbrev gs := gensFor 6018 151 6018
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6018 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6018 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6018 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 6018 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103]]
theorem level6018 : Covers 6018 gs 6018 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6018_N59
theorem fallback : checkGen 6018 151 = true := check_of_cover (by decide) level6018
end Q6018
namespace Q6020
def allowed : List Nat := [3, 13, 41, 47, 61]
abbrev gs := gensFor 6020 151 6020
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 6020 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [13]]
theorem level20 : Covers 6020 gs 20 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words20 : List (List Nat) := [[41], [61]]
theorem level140 : Covers 6020 gs 140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words20)
    level20 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words140 : List (List Nat) := [[3, 47]]
theorem level6020 : Covers 6020 gs 6020 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=43) (words:=words140)
    level140 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6020_N43
theorem fallback : checkGen 6020 151 = true := check_of_cover (by decide) level6020
end Q6020
namespace Q6030
def allowed : List Nat := [7, 11, 19, 37, 103]
abbrev gs := gensFor 6030 151 6030
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6030 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6030 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 6030 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 6030 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 103]]
theorem level6030 : Covers 6030 gs 6030 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6030_N67
theorem fallback : checkGen 6030 151 = true := check_of_cover (by decide) level6030
end Q6030
namespace Q6042
def allowed : List Nat := [5, 7, 11, 13, 23, 83]
abbrev gs := gensFor 6042 151 6042
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6042 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6042 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6042 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 6042 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23], [11, 83]]
theorem level6042 : Covers 6042 gs 6042 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=53) (rounds:=4) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6042 151 = true := check_of_cover (by decide) level6042
end Q6042
namespace Q6048
def allowed : List Nat := [5, 11, 13, 17, 29, 61, 149]
abbrev gs := gensFor 6048 151 6048
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6048 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level32 : Covers 6048 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=3) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 13]]
theorem level864 : Covers 6048 gs 864 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words864 : List (List Nat) := [[29, 149], [5, 17, 61]]
theorem level6048 : Covers 6048 gs 6048 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words864)
    level864 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6048 151 = true := check_of_cover (by decide) level6048
end Q6048
namespace Q6060
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 6060 151 6060
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 6060 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 6060 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 6060 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level6060 : Covers 6060 gs 6060 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6060_N101
theorem fallback : checkGen 6060 151 = true := check_of_cover (by decide) level6060
end Q6060
namespace Q6072
def allowed : List Nat := [5, 7, 13, 17, 53, 61, 73]
abbrev gs := gensFor 6072 151 6072
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6072 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 6072 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 6072 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level264 : Covers 6072 gs 264 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words264 : List (List Nat) := [[5, 53], [13, 61]]
theorem level6072 : Covers 6072 gs 6072 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=4) (words:=words264)
    level264 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6072 151 = true := check_of_cover (by decide) level6072
end Q6072
namespace Q6084
def allowed : List Nat := [5, 7, 37]
abbrev gs := gensFor 6084 151 6084
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6084 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 6084 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 6084 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level6084 : Covers 6084 gs 6084 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=169) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6084_N169
theorem fallback : checkGen 6084 151 = true := check_of_cover (by decide) level6084
end Q6084
namespace Q6090
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 6090 151 6090
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6090 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6090 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 6090 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 6090 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 6090 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level6090 : Covers 6090 gs 6090 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6090 151 = true := check_of_cover (by decide) level6090
end Q6090
namespace Q6120
def allowed : List Nat := [7, 11, 19, 41, 73, 103]
abbrev gs := gensFor 6120 152 6120
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6120 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 6120 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level72 : Covers 6120 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level360 : Covers 6120 gs 360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words360 : List (List Nat) := [[19, 19], [7, 103]]
theorem level6120 : Covers 6120 gs 6120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words360)
    level360 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6120 152 = true := check_of_cover (by decide) level6120
end Q6120
namespace Q6132
def allowed : List Nat := [5, 11, 13, 23]
abbrev gs := gensFor 6132 152 6132
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6132 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 6132 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 6132 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13], [5, 5]]
theorem level84 : Covers 6132 gs 84 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words84 : List (List Nat) := [[11, 23]]
theorem level6132 : Covers 6132 gs 6132 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words84)
    level84 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6132_N73
theorem fallback : checkGen 6132 152 = true := check_of_cover (by decide) level6132
end Q6132
namespace Q6138
def allowed : List Nat := [5, 7, 13, 17, 19, 61]
abbrev gs := gensFor 6138 152 6138
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6138 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6138 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 6138 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19]]
theorem level198 : Covers 6138 gs 198 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words198 : List (List Nat) := [[5, 7, 17], [13, 61]]
theorem level6138 : Covers 6138 gs 6138 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words198)
    level198 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6138 152 = true := check_of_cover (by decide) level6138
end Q6138
namespace Q6150
def allowed : List Nat := [7, 11, 13, 151]
abbrev gs := gensFor 6150 152 6150
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6150 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6150 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 6150 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 6150 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151]]
theorem level6150 : Covers 6150 gs 6150 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6150_N41
theorem fallback : checkGen 6150 152 = true := check_of_cover (by decide) level6150
end Q6150
namespace Q6156
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 6156 152 6156
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6156 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 6156 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level324 : Covers 6156 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6156_N81
def words324 : List (List Nat) := [[5, 5, 13]]
theorem level6156 : Covers 6156 gs 6156 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=9) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6156 152 = true := check_of_cover (by decide) level6156
end Q6156
namespace Q6160
def allowed : List Nat := [3, 13, 17, 19, 41, 59, 107]
abbrev gs := gensFor 6160 152 6160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3], [13]]
theorem level16 : Covers 6160 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level80 : Covers 6160 gs 80 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words80 : List (List Nat) := [[3, 3, 3, 3], [3, 107]]
theorem level560 : Covers 6160 gs 560 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words80)
    level80 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words560 : List (List Nat) := [[19, 59], [41, 41]]
theorem level6160 : Covers 6160 gs 6160 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=3) (words:=words560)
    level560 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6160 152 = true := check_of_cover (by decide) level6160
end Q6160
namespace Q6162
def allowed : List Nat := [5, 7, 47]
abbrev gs := gensFor 6162 152 6162
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6162 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6162 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6162 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 6162 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[5, 47]]
theorem level6162 : Covers 6162 gs 6162 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=79) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6162_N79
theorem fallback : checkGen 6162 152 = true := check_of_cover (by decide) level6162
end Q6162
namespace Q6174
def allowed : List Nat := [5, 19, 37]
abbrev gs := gensFor 6174 152 6174
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6174 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6174 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 6174 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19, 37]]
theorem level6174 : Covers 6174 gs 6174 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=343) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6174_N343
theorem fallback : checkGen 6174 152 = true := check_of_cover (by decide) level6174
end Q6174
namespace Q6180
def allowed : List Nat := [7, 11, 13, 17, 43]
abbrev gs := gensFor 6180 152 6180
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 6180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 6180 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 6180 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[11, 11, 7, 43]]
theorem level6180 : Covers 6180 gs 6180 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6180_N103
theorem fallback : checkGen 6180 152 = true := check_of_cover (by decide) level6180
end Q6180
namespace Q6204
def allowed : List Nat := [5, 7, 13, 19]
abbrev gs := gensFor 6204 152 6204
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6204 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 6204 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 6204 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level132 : Covers 6204 gs 132 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words132 : List (List Nat) := [[7, 19]]
theorem level6204 : Covers 6204 gs 6204 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words132)
    level132 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6204_N47
theorem fallback : checkGen 6204 152 = true := check_of_cover (by decide) level6204
end Q6204
namespace Q6210
def allowed : List Nat := [7, 11, 31, 61, 109]
abbrev gs := gensFor 6210 152 6210
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level54 : Covers 6210 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [7, 31]]
theorem level270 : Covers 6210 gs 270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words270 : List (List Nat) := [[31, 61]]
theorem level6210 : Covers 6210 gs 6210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words270)
    level270 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6210 152 = true := check_of_cover (by decide) level6210
end Q6210
namespace Q6216
def allowed : List Nat := [5, 11, 17, 73, 101]
abbrev gs := gensFor 6216 152 6216
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6216 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 6216 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 6216 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[5, 5], [73]]
theorem level168 : Covers 6216 gs 168 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words168 : List (List Nat) := [[5, 101]]
theorem level6216 : Covers 6216 gs 6216 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words168)
    level168 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6216_N37
theorem fallback : checkGen 6216 152 = true := check_of_cover (by decide) level6216
end Q6216
namespace Q6222
def allowed : List Nat := [5, 7, 73, 103]
abbrev gs := gensFor 6222 152 6222
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6222 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6222 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6222 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 6222 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103, 7, 73]]
theorem level6222 : Covers 6222 gs 6222 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6222_N61
theorem fallback : checkGen 6222 152 = true := check_of_cover (by decide) level6222
end Q6222
namespace Q6240
def allowed : List Nat := [7, 11, 23, 31, 97, 131]
abbrev gs := gensFor 6240 152 6240
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6240 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 6240 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[7, 23]]
theorem level96 : Covers 6240 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 6240 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [11, 131]]
theorem level6240 : Covers 6240 gs 6240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6240 152 = true := check_of_cover (by decide) level6240
end Q6240
namespace Q6258
def allowed : List Nat := [5, 13, 19, 43]
abbrev gs := gensFor 6258 152 6258
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6258 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6258 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 6258 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 6258 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level6258 : Covers 6258 gs 6258 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q6258_N149
theorem fallback : checkGen 6258 152 = true := check_of_cover (by decide) level6258
end Q6258
namespace Q6270
def allowed : List Nat := [7, 13, 17, 23, 31, 41, 61, 127]
abbrev gs := gensFor 6270 152 6270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 6270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 6270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 6270 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 6270 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 6270 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[13, 127], [7, 23, 41]]
theorem level6270 : Covers 6270 gs 6270 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 6270 152 = true := check_of_cover (by decide) level6270
end Q6270
end FM06.Lower.C0.Chunk0After4098
