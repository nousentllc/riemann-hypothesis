import Chunk0Stage

namespace FM06.OrderWitness
open Ankeny.Checker
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card47 : Nat.card (ZMod 47)ˣ = 46 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (47 ^ (0 + 1)) = 46
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 47)]
  decide

private theorem card53 : Nat.card (ZMod 53)ˣ = 52 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (53 ^ (0 + 1)) = 52
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 53)]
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

private theorem card81 : Nat.card (ZMod 81)ˣ = 54 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (3 + 1)) = 54
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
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

private theorem card137 : Nat.card (ZMod 137)ˣ = 136 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (137 ^ (0 + 1)) = 136
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 137)]
  decide

private theorem card139 : Nat.card (ZMod 139)ˣ = 138 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (139 ^ (0 + 1)) = 138
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 139)]
  decide

private theorem card343 : Nat.card (ZMod 343)ˣ = 294 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (2 + 1)) = 294
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

private theorem card361 : Nat.card (ZMod 361)ˣ = 342 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (19 ^ (1 + 1)) = 342
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 19)]
  decide

theorem reaches_Q4110_N137 : reachesAll 137 [31] = true := by
  apply reaches_of_primitive_tests (a:=31) (by decide) (by decide) (by decide)
  rw [card137]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (17))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4110_N137

theorem reaches_Q4116_N343 : reachesAll 343 [236] = true := by
  apply reaches_of_primitive_tests (a:=236) (by decide) (by decide) (by decide)
  rw [card343]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4116_N343

theorem reaches_Q4130_N59 : reachesAll 59 [23] = true := by
  apply reaches_of_primitive_tests (a:=23) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q4130_N59

theorem reaches_Q4134_N53 : reachesAll 53 [26] = true := by
  apply reaches_of_primitive_tests (a:=26) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4134_N53

theorem reaches_Q4170_N139 : reachesAll 139 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card139]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (23)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4170_N139

theorem reaches_Q4212_N81 : reachesAll 81 [5] = true := by
  apply reaches_of_primitive_tests (a:=5) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4212_N81

theorem reaches_Q4230_N47 : reachesAll 47 [44] = true := by
  apply reaches_of_primitive_tests (a:=44) (by decide) (by decide) (by decide)
  rw [card47]
  intro p hp hd
  have expanded : p ∣ 2 * (23) := hd
  have possible : p = 2 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q4230_N47

theorem reaches_Q4242_N101 : reachesAll 101 [26] = true := by
  apply reaches_of_primitive_tests (a:=26) (by decide) (by decide) (by decide)
  rw [card101]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4242_N101

theorem reaches_Q4260_N71 : reachesAll 71 [61] = true := by
  apply reaches_of_primitive_tests (a:=61) (by decide) (by decide) (by decide)
  rw [card71]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (7)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4260_N71

theorem reaches_Q4270_N61 : reachesAll 61 [10] = true := by
  apply reaches_of_primitive_tests (a:=10) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4270_N61

theorem reaches_Q4326_N103 : reachesAll 103 [43] = true := by
  apply reaches_of_primitive_tests (a:=43) (by decide) (by decide) (by decide)
  rw [card103]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (17)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 17 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4326_N103

theorem reaches_Q4332_N361 : reachesAll 361 [13] = true := by
  apply reaches_of_primitive_tests (a:=13) (by decide) (by decide) (by decide)
  rw [card361]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (19))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 19 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4332_N361

theorem reaches_Q4356_N121 : reachesAll 121 [73] = true := by
  apply reaches_of_primitive_tests (a:=73) (by decide) (by decide) (by decide)
  rw [card121]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (11)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4356_N121

theorem reaches_Q4380_N73 : reachesAll 73 [68] = true := by
  apply reaches_of_primitive_tests (a:=68) (by decide) (by decide) (by decide)
  rw [card73]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (3)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4380_N73

theorem reaches_Q4422_N67 : reachesAll 67 [7] = true := by
  apply reaches_of_primitive_tests (a:=7) (by decide) (by decide) (by decide)
  rw [card67]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (11)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q4422_N67

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0After4098
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q4104
def allowed : List Nat := [5, 7, 11, 17, 31, 59]
abbrev gs := gensFor 4104 138 4104
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4104 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level8 : Covers 4104 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level216 : Covers 4104 gs 216 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words216 : List (List Nat) := [[7, 31], [11, 59]]
theorem level4104 : Covers 4104 gs 4104 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words216)
    level216 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4104 138 = true := check_of_cover (by decide) level4104
end Q4104
namespace Q4110
def allowed : List Nat := [7, 11, 31]
abbrev gs := gensFor 4110 138 4110
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4110 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4110 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 4110 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level4110 : Covers 4110 gs 4110 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=137) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4110_N137
theorem fallback : checkGen 4110 138 = true := check_of_cover (by decide) level4110
end Q4110
namespace Q4116
def allowed : List Nat := [5, 11, 13]
abbrev gs := gensFor 4116 138 4116
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4116 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4116 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 4116 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13, 5, 5, 5, 5]]
theorem level4116 : Covers 4116 gs 4116 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=343) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4116_N343
theorem fallback : checkGen 4116 138 = true := check_of_cover (by decide) level4116
end Q4116
namespace Q4128
def allowed : List Nat := [5, 7, 13, 17, 37, 97]
abbrev gs := gensFor 4128 138 4128
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4128 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level32 : Covers 4128 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 13]]
theorem level96 : Covers 4128 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97], [17, 17], [13, 37]]
theorem level4128 : Covers 4128 gs 4128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=3) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4128 138 = true := check_of_cover (by decide) level4128
end Q4128
namespace Q4130
def allowed : List Nat := [3, 11, 31, 47]
abbrev gs := gensFor 4130 138 4130
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4130 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4130 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 4130 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 4130 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[3, 47]]
theorem level4130 : Covers 4130 gs 4130 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4130_N59
theorem fallback : checkGen 4130 138 = true := check_of_cover (by decide) level4130
end Q4130
namespace Q4134
def allowed : List Nat := [5, 7, 79]
abbrev gs := gensFor 4134 138 4134
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4134 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4134 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4134 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level78 : Covers 4134 gs 78 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words78 : List (List Nat) := [[79]]
theorem level4134 : Covers 4134 gs 4134 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words78)
    level78 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4134_N53
theorem fallback : checkGen 4134 138 = true := check_of_cover (by decide) level4134
end Q4134
namespace Q4140
def allowed : List Nat := [7, 13, 17, 19, 37, 97]
abbrev gs := gensFor 4140 138 4140
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4140 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4140 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [17]]
theorem level36 : Covers 4140 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 4140 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[19, 19], [13, 97]]
theorem level4140 : Covers 4140 gs 4140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=5) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4140 138 = true := check_of_cover (by decide) level4140
end Q4140
namespace Q4158
def allowed : List Nat := [5, 13, 17, 89, 109]
abbrev gs := gensFor 4158 138 4158
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4158 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4158 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level54 : Covers 4158 gs 54 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=8) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words54 : List (List Nat) := [[109], [5, 5, 13]]
theorem level378 : Covers 4158 gs 378 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words54)
    level54 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words378 : List (List Nat) := [[17, 89]]
theorem level4158 : Covers 4158 gs 4158 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words378)
    level378 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4158 138 = true := check_of_cover (by decide) level4158
end Q4158
namespace Q4170
def allowed : List Nat := [7, 11, 61]
abbrev gs := gensFor 4170 138 4170
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4170 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4170 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4170 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 4170 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[61]]
theorem level4170 : Covers 4170 gs 4170 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=139) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4170_N139
theorem fallback : checkGen 4170 138 = true := check_of_cover (by decide) level4170
end Q4170
namespace Q4176
def allowed : List Nat := [5, 7, 13, 17, 19, 103]
abbrev gs := gensFor 4176 138 4176
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4176 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
theorem level16 : Covers 4176 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [7, 7]]
theorem level144 : Covers 4176 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[17, 17], [7, 103], [7, 13, 19]]
theorem level4176 : Covers 4176 gs 4176 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=3) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4176 138 = true := check_of_cover (by decide) level4176
end Q4176
namespace Q4180
def allowed : List Nat := [3, 7, 13, 17, 41]
abbrev gs := gensFor 4180 139 4180
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4180 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 4180 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [13]]
theorem level20 : Covers 4180 gs 20 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words20 : List (List Nat) := [[3, 7], [41]]
theorem level220 : Covers 4180 gs 220 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words20)
    level20 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words220 : List (List Nat) := [[13, 17], [3, 3, 7, 7]]
theorem level4180 : Covers 4180 gs 4180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words220)
    level220 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4180 139 = true := check_of_cover (by decide) level4180
end Q4180
namespace Q4182
def allowed : List Nat := [5, 7, 73, 103]
abbrev gs := gensFor 4182 139 4182
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4182 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4182 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4182 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 4182 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103], [7, 73]]
theorem level4182 : Covers 4182 gs 4182 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=41) (rounds:=3) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4182 139 = true := check_of_cover (by decide) level4182
end Q4182
namespace Q4186
def allowed : List Nat := [3, 5, 61, 73]
abbrev gs := gensFor 4186 139 4186
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4186 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4186 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level14 : Covers 4186 gs 14 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words14 : List (List Nat) := [[3, 5]]
theorem level182 : Covers 4186 gs 182 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words14)
    level14 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words182 : List (List Nat) := [[3, 61], [5, 73]]
theorem level4186 : Covers 4186 gs 4186 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=6) (words:=words182)
    level182 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4186 139 = true := check_of_cover (by decide) level4186
end Q4186
namespace Q4200
def allowed : List Nat := [11, 13, 17, 29, 73, 101, 113]
abbrev gs := gensFor 4200 139 4200
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4200 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 4200 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 4200 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level600 : Covers 4200 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[101, 101], [13, 29, 113]]
theorem level4200 : Covers 4200 gs 4200 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4200 139 = true := check_of_cover (by decide) level4200
end Q4200
namespace Q4212
def allowed : List Nat := [5, 7, 11, 59, 139]
abbrev gs := gensFor 4212 139 4212
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4212 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4212 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level324 : Covers 4212 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4212_N81
def words324 : List (List Nat) := [[11, 59], [7, 139]]
theorem level4212 : Covers 4212 gs 4212 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4212 139 = true := check_of_cover (by decide) level4212
end Q4212
namespace Q4218
def allowed : List Nat := [5, 7, 13, 23, 137]
abbrev gs := gensFor 4218 139 4218
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4218 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4218 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4218 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level114 : Covers 4218 gs 114 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words114 : List (List Nat) := [[5, 23], [5, 137]]
theorem level4218 : Covers 4218 gs 4218 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=37) (rounds:=6) (words:=words114)
    level114 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4218 139 = true := check_of_cover (by decide) level4218
end Q4218
namespace Q4224
def allowed : List Nat := [5, 7, 29, 41, 53]
abbrev gs := gensFor 4224 139 4224
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4224 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
def gens1 : List Nat := words1.map fun w => w.prod % 128
theorem sweep1_1 : FM06.Chunk0.sweep 128 gens1 2 = 226146121518031232785070281624135925922 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 128 gens1 1 2 = 226146121518031232785070281624135925922 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 128 gens1 226146121518031232785070281624135925922 = 226187659892950286299898836781291964586 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 128 gens1 2 2 = 226187659892950286299898836781291964586 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 128 gens1 226187659892950286299898836781291964586 = 226852314495276222319284859846246705834 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 128 gens1 3 2 = 226852314495276222319284859846246705834 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 128 gens1 226852314495276222319284859846246705834 = 226854911280625642308916404954512140970 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 128 gens1 4 2 = 226854911280625642308916404954512140970 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem level128 : Covers 4224 gs 128 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=128) (rounds:=4) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 128 (FM06.Chunk0.closeN 128 gens1 4 2) = true; rw [mask1_4]; decide +kernel)
def words128 : List (List Nat) := [[5, 5, 41]]
theorem level384 : Covers 4224 gs 384 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words128)
    level128 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words384 : List (List Nat) := [[29, 53]]
theorem level4224 : Covers 4224 gs 4224 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words384)
    level384 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4224 139 = true := check_of_cover (by decide) level4224
end Q4224
namespace Q4230
def allowed : List Nat := [7, 11, 13, 19, 37]
abbrev gs := gensFor 4230 139 4230
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4230 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4230 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 4230 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4230 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13]]
theorem level4230 : Covers 4230 gs 4230 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=47) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4230_N47
theorem fallback : checkGen 4230 139 = true := check_of_cover (by decide) level4230
end Q4230
namespace Q4242
def allowed : List Nat := [5, 13, 19, 127]
abbrev gs := gensFor 4242 139 4242
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4242 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4242 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4242 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 4242 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[127]]
theorem level4242 : Covers 4242 gs 4242 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=101) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4242_N101
theorem fallback : checkGen 4242 139 = true := check_of_cover (by decide) level4242
end Q4242
namespace Q4260
def allowed : List Nat := [7, 13, 17, 61]
abbrev gs := gensFor 4260 139 4260
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4260 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4260 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4260 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4260 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level4260 : Covers 4260 gs 4260 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=71) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4260_N71
theorem fallback : checkGen 4260 139 = true := check_of_cover (by decide) level4260
end Q4260
namespace Q4270
def allowed : List Nat := [3, 11, 31, 71]
abbrev gs := gensFor 4270 139 4270
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4270 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4270 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 4270 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [31]]
theorem level70 : Covers 4270 gs 70 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words70 : List (List Nat) := [[71]]
theorem level4270 : Covers 4270 gs 4270 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words70)
    level70 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4270_N61
theorem fallback : checkGen 4270 139 = true := check_of_cover (by decide) level4270
end Q4270
namespace Q4278
def allowed : List Nat := [5, 7, 83, 139]
abbrev gs := gensFor 4278 139 4278
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4278 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4278 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4278 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level138 : Covers 4278 gs 138 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words138 : List (List Nat) := [[139], [5, 83]]
theorem level4278 : Covers 4278 gs 4278 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words138)
    level138 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4278 139 = true := check_of_cover (by decide) level4278
end Q4278
namespace Q4284
def allowed : List Nat := [5, 11, 23, 37, 73, 101]
abbrev gs := gensFor 4284 139 4284
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4284 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 4284 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 4284 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 4284 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[11, 23], [5, 101]]
theorem level4284 : Covers 4284 gs 4284 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4284 139 = true := check_of_cover (by decide) level4284
end Q4284
namespace Q4290
def allowed : List Nat := [7, 17, 19, 31, 61, 139]
abbrev gs := gensFor 4290 139 4290
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4290 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4290 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 4290 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 4290 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 4290 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[19, 139]]
theorem level4290 : Covers 4290 gs 4290 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4290 139 = true := check_of_cover (by decide) level4290
end Q4290
namespace Q4320
def allowed : List Nat := [7, 11, 13, 19, 23, 97, 101]
abbrev gs := gensFor 4320 140 4320
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level32 : Covers 4320 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[97], [7, 23]]
theorem level864 : Covers 4320 gs 864 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=27) (rounds:=5) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words864 : List (List Nat) := [[7, 13, 19], [7, 11, 101]]
theorem level4320 : Covers 4320 gs 4320 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words864)
    level864 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4320 140 = true := check_of_cover (by decide) level4320
end Q4320
namespace Q4326
def allowed : List Nat := [5, 13, 19, 43]
abbrev gs := gensFor 4326 140 4326
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4326 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4326 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4326 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13], [19]]
theorem level42 : Covers 4326 gs 42 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words42 : List (List Nat) := [[43]]
theorem level4326 : Covers 4326 gs 4326 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=103) (words:=words42)
    level42 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4326_N103
theorem fallback : checkGen 4326 140 = true := check_of_cover (by decide) level4326
end Q4326
namespace Q4332
def allowed : List Nat := [5, 7, 13]
abbrev gs := gensFor 4332 140 4332
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4332 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4332 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level12 : Covers 4332 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level4332 : Covers 4332 gs 4332 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=361) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4332_N361
theorem fallback : checkGen 4332 140 = true := check_of_cover (by decide) level4332
end Q4332
namespace Q4340
def allowed : List Nat := [3, 13, 41, 47, 61]
abbrev gs := gensFor 4340 140 4340
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4340 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 4340 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [13]]
theorem level20 : Covers 4340 gs 20 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words20 : List (List Nat) := [[41], [61]]
theorem level140 : Covers 4340 gs 140 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words20)
    level20 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words140 : List (List Nat) := [[3, 47]]
theorem level4340 : Covers 4340 gs 4340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=14) (words:=words140)
    level140 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4340 140 = true := check_of_cover (by decide) level4340
end Q4340
namespace Q4350
def allowed : List Nat := [7, 11, 13, 43]
abbrev gs := gensFor 4350 140 4350
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4350 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4350 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 4350 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7], [13]]
theorem level150 : Covers 4350 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=3) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[7, 43]]
theorem level4350 : Covers 4350 gs 4350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4350 140 = true := check_of_cover (by decide) level4350
end Q4350
namespace Q4356
def allowed : List Nat := [5, 7, 73]
abbrev gs := gensFor 4356 140 4356
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4356 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4356 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 4356 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[73]]
theorem level4356 : Covers 4356 gs 4356 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=121) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4356_N121
theorem fallback : checkGen 4356 140 = true := check_of_cover (by decide) level4356
end Q4356
namespace Q4368
def allowed : List Nat := [5, 11, 17, 29, 41, 59, 97, 131]
abbrev gs := gensFor 4368 140 4368
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4368 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level16 : Covers 4368 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 4368 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[97], [5, 29]]
theorem level336 : Covers 4368 gs 336 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words336 : List (List Nat) := [[41, 41], [59, 131]]
theorem level4368 : Covers 4368 gs 4368 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words336)
    level336 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4368 140 = true := check_of_cover (by decide) level4368
end Q4368
namespace Q4370
def allowed : List Nat := [3, 7, 11, 127]
abbrev gs := gensFor 4370 140 4370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[3]]
theorem level10 : Covers 4370 gs 10 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words10 : List (List Nat) := [[11], [3, 7]]
theorem level190 : Covers 4370 gs 190 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words10)
    level10 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words190 : List (List Nat) := [[3, 127], [11, 11, 11]]
theorem level4370 : Covers 4370 gs 4370 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=3) (words:=words190)
    level190 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4370 140 = true := check_of_cover (by decide) level4370
end Q4370
namespace Q4380
def allowed : List Nat := [7, 13, 17, 37, 61]
abbrev gs := gensFor 4380 140 4380
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4380 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 4380 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 4380 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 4380 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61, 13, 37]]
theorem level4380 : Covers 4380 gs 4380 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=73) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4380_N73
theorem fallback : checkGen 4380 140 = true := check_of_cover (by decide) level4380
end Q4380
namespace Q4386
def allowed : List Nat := [5, 7, 41, 103]
abbrev gs := gensFor 4386 140 4386
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4386 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4386 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4386 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level102 : Covers 4386 gs 102 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words102 : List (List Nat) := [[103], [5, 41]]
theorem level4386 : Covers 4386 gs 4386 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words102)
    level102 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4386 140 = true := check_of_cover (by decide) level4386
end Q4386
namespace Q4410
def allowed : List Nat := [11, 19, 37, 41]
abbrev gs := gensFor 4410 140 4410
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 4410 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 4410 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[19, 19], [11, 41]]
theorem level4410 : Covers 4410 gs 4410 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4410 140 = true := check_of_cover (by decide) level4410
end Q4410
namespace Q4416
def allowed : List Nat := [5, 7, 11, 13]
abbrev gs := gensFor 4416 140 4416
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4416 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [7]]
def gens1 : List Nat := words1.map fun w => w.prod % 64
theorem sweep1_1 : FM06.Chunk0.sweep 64 gens1 2 = 2317814526218601122 := by decide +kernel
theorem mask1_1 : FM06.Chunk0.closeN 64 gens1 1 2 = 2317814526218601122 := by
  exact sweep1_1
theorem sweep1_2 : FM06.Chunk0.sweep 64 gens1 2317814526218601122 = 12261798384146481834 := by decide +kernel
theorem mask1_2 : FM06.Chunk0.closeN 64 gens1 2 2 = 12261798384146481834 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_1, sweep1_2]
theorem sweep1_3 : FM06.Chunk0.sweep 64 gens1 12261798384146481834 = 12297829382338816682 := by decide +kernel
theorem mask1_3 : FM06.Chunk0.closeN 64 gens1 3 2 = 12297829382338816682 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_2, sweep1_3]
theorem sweep1_4 : FM06.Chunk0.sweep 64 gens1 12297829382338816682 = 12297829382473034410 := by decide +kernel
theorem mask1_4 : FM06.Chunk0.closeN 64 gens1 4 2 = 12297829382473034410 := by
  rw [FM06.Chunk0.CRT.closeN_succ_right, mask1_3, sweep1_4]
theorem level64 : Covers 4416 gs 64 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=64) (rounds:=4) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by change FM06.Chunk0.coversUnits 64 (FM06.Chunk0.closeN 64 gens1 4 2) = true; rw [mask1_4]; decide +kernel)
def words64 : List (List Nat) := [[5, 13]]
theorem level192 : Covers 4416 gs 192 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words64)
    level64 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words192 : List (List Nat) := [[5, 7, 11]]
theorem level4416 : Covers 4416 gs 4416 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words192)
    level192 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4416 140 = true := check_of_cover (by decide) level4416
end Q4416
namespace Q4420
def allowed : List Nat := [3, 7, 11, 29, 41]
abbrev gs := gensFor 4420 140 4420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[3]]
theorem level4 : Covers 4420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[3, 3], [3, 11]]
theorem level20 : Covers 4420 gs 20 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words20 : List (List Nat) := [[3, 7], [41]]
theorem level260 : Covers 4420 gs 260 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words20)
    level20 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words260 : List (List Nat) := [[3, 3, 29]]
theorem level4420 : Covers 4420 gs 4420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=7) (words:=words260)
    level260 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 4420 140 = true := check_of_cover (by decide) level4420
end Q4420
namespace Q4422
def allowed : List Nat := [5, 7, 19, 23]
abbrev gs := gensFor 4422 140 4422
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 4422 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 4422 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level6 : Covers 4422 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level66 : Covers 4422 gs 66 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words66 : List (List Nat) := [[7, 19, 23, 23]]
theorem level4422 : Covers 4422 gs 4422 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=67) (words:=words66)
    level66 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q4422_N67
theorem fallback : checkGen 4422 140 = true := check_of_cover (by decide) level4422
end Q4422
end FM06.Lower.C0.Chunk0After4098
