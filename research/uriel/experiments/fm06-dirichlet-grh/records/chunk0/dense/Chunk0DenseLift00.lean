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

private theorem card49 : Nat.card (ZMod 49)ˣ = 42 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (1 + 1)) = 42
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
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

private theorem card81 : Nat.card (ZMod 81)ˣ = 54 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (3 ^ (3 + 1)) = 54
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
  decide

private theorem card107 : Nat.card (ZMod 107)ˣ = 106 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (107 ^ (0 + 1)) = 106
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 107)]
  decide

private theorem card125 : Nat.card (ZMod 125)ˣ = 100 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (5 ^ (2 + 1)) = 100
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
  decide

private theorem card127 : Nat.card (ZMod 127)ˣ = 126 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (127 ^ (0 + 1)) = 126
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 127)]
  decide

private theorem card149 : Nat.card (ZMod 149)ˣ = 148 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (149 ^ (0 + 1)) = 148
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 149)]
  decide

private theorem card191 : Nat.card (ZMod 191)ˣ = 190 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (191 ^ (0 + 1)) = 190
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 191)]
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

private theorem card593 : Nat.card (ZMod 593)ˣ = 592 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (593 ^ (0 + 1)) = 592
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 593)]
  decide

private theorem card599 : Nat.card (ZMod 599)ˣ = 598 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (599 ^ (0 + 1)) = 598
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 599)]
  decide

private theorem card601 : Nat.card (ZMod 601)ˣ = 600 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (601 ^ (0 + 1)) = 600
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 601)]
  decide

theorem reaches_Q123900_N59 : reachesAll 59 [23] = true := by
  apply reaches_of_primitive_tests (a:=23) (by decide) (by decide) (by decide)
  rw [card59]
  intro p hp hd
  have expanded : p ∣ 2 * (29) := hd
  have possible : p = 2 ∨ p = 29 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q123900_N59

theorem reaches_Q124020_N53 : reachesAll 53 [33] = true := by
  apply reaches_of_primitive_tests (a:=33) (by decide) (by decide) (by decide)
  rw [card53]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (13)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 13 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124020_N53

theorem reaches_Q124110_N197 : reachesAll 197 [79] = true := by
  apply reaches_of_primitive_tests (a:=79) (by decide) (by decide) (by decide)
  rw [card197]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (7 * (7))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 7 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124110_N197

theorem reaches_Q124320_N37 : reachesAll 37 [24] = true := by
  apply reaches_of_primitive_tests (a:=24) (by decide) (by decide) (by decide)
  rw [card37]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124320_N37

theorem reaches_Q124440_N61 : reachesAll 61 [55] = true := by
  apply reaches_of_primitive_tests (a:=55) (by decide) (by decide) (by decide)
  rw [card61]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124440_N61

theorem reaches_Q124530_N593 : reachesAll 593 [75] = true := by
  apply reaches_of_primitive_tests (a:=75) (by decide) (by decide) (by decide)
  rw [card593]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (2 * (37)))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124530_N593

theorem reaches_Q124740_N81 : reachesAll 81 [59] = true := by
  apply reaches_of_primitive_tests (a:=59) (by decide) (by decide) (by decide)
  rw [card81]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (3))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 3 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q124740_N81

theorem reaches_Q125160_N149 : reachesAll 149 [57] = true := by
  apply reaches_of_primitive_tests (a:=57) (by decide) (by decide) (by decide)
  rw [card149]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (37)) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 37 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q125160_N149

theorem reaches_Q125190_N107 : reachesAll 107 [80] = true := by
  apply reaches_of_primitive_tests (a:=80) (by decide) (by decide) (by decide)
  rw [card107]
  intro p hp hd
  have expanded : p ∣ 2 * (53) := hd
  have possible : p = 2 ∨ p = 53 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53))] using expanded
  rcases possible with rfl | rfl <;> decide +kernel
#print axioms reaches_Q125190_N107

theorem reaches_Q125370_N199 : reachesAll 199 [133] = true := by
  apply reaches_of_primitive_tests (a:=133) (by decide) (by decide) (by decide)
  rw [card199]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (11))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 11 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q125370_N199

theorem reaches_Q125460_N41 : reachesAll 41 [34] = true := by
  apply reaches_of_primitive_tests (a:=34) (by decide) (by decide) (by decide)
  rw [card41]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q125460_N41

theorem reaches_Q125730_N127 : reachesAll 127 [101] = true := by
  apply reaches_of_primitive_tests (a:=101) (by decide) (by decide) (by decide)
  rw [card127]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (3 * (7))) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q125730_N127

theorem reaches_Q125790_N599 : reachesAll 599 [115] = true := by
  apply reaches_of_primitive_tests (a:=115) (by decide) (by decide) (by decide)
  rw [card599]
  intro p hp hd
  have expanded : p ∣ 2 * (13 * (23)) := hd
  have possible : p = 2 ∨ p = 13 ∨ p = 23 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q125790_N599

theorem reaches_Q126000_N125 : reachesAll 125 [33] = true := by
  apply reaches_of_primitive_tests (a:=33) (by decide) (by decide) (by decide)
  rw [card125]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (5 * (5))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q126000_N125

theorem reaches_Q126060_N191 : reachesAll 191 [141] = true := by
  apply reaches_of_primitive_tests (a:=141) (by decide) (by decide) (by decide)
  rw [card191]
  intro p hp hd
  have expanded : p ∣ 2 * (5 * (19)) := hd
  have possible : p = 2 ∨ p = 5 ∨ p = 19 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q126060_N191

theorem reaches_Q126210_N601 : reachesAll 601 [429] = true := by
  apply reaches_of_primitive_tests (a:=429) (by decide) (by decide) (by decide)
  rw [card601]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (2 * (3 * (5 * (5))))) := hd
  have possible : p = 2 ∨ p = 2 ∨ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 5 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] using expanded
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q126210_N601

theorem reaches_Q126420_N49 : reachesAll 49 [12] = true := by
  apply reaches_of_primitive_tests (a:=12) (by decide) (by decide) (by decide)
  rw [card49]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7)) := hd
  have possible : p = 2 ∨ p = 3 ∨ p = 7 := by
    simpa only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)), (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] using expanded
  rcases possible with rfl | rfl | rfl <;> decide +kernel
#print axioms reaches_Q126420_N49

end FM06.OrderWitness
namespace FM06.Lower.C0.Chunk0Dense
open LLS.Check Ankeny.Checker FM06.Search
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Q123900
def allowed : List Nat := [11, 13, 17, 31, 53, 271]
abbrev gs := gensFor 123900 275 123900
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 123900 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 123900 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 123900 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level300 : Covers 123900 gs 300 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words300 : List (List Nat) := [[17, 53]]
theorem level2100 : Covers 123900 gs 2100 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words300)
    level300 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2100 : List (List Nat) := [[31, 271]]
theorem level123900 : Covers 123900 gs 123900 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=59) (words:=words2100)
    level2100 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q123900_N59
theorem fallback : checkGen 123900 275 = true := check_of_cover (by decide) level123900
end Q123900
namespace Q124020
def allowed : List Nat := [7, 11, 17, 19, 23, 29, 37, 103, 181]
abbrev gs := gensFor 124020 275 124020
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124020 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 124020 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17], [29]]
theorem level36 : Covers 124020 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 124020 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181], [19, 19], [7, 103]]
theorem level2340 : Covers 124020 gs 2340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2340 : List (List Nat) := [[11, 23, 37]]
theorem level124020 : Covers 124020 gs 124020 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=53) (words:=words2340)
    level2340 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124020_N53
theorem fallback : checkGen 124020 275 = true := check_of_cover (by decide) level124020
end Q124020
namespace Q124080
def allowed : List Nat := [7, 13, 17, 19, 37, 59, 97, 139, 179, 241]
abbrev gs := gensFor 124080 275 124080
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124080 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level16 : Covers 124080 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17]]
theorem level48 : Covers 124080 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 124080 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241], [13, 37]]
theorem level2640 : Covers 124080 gs 2640 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2640 : List (List Nat) := [[19, 139], [59, 179]]
theorem level124080 : Covers 124080 gs 124080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=47) (rounds:=4) (words:=words2640)
    level2640 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124080 275 = true := check_of_cover (by decide) level124080
end Q124080
namespace Q124110
def allowed : List Nat := [11, 13, 19, 37, 97, 181, 271]
abbrev gs := gensFor 124110 275 124110
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124110 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 124110 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 124110 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 124110 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 124110 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97]]
theorem level124110 : Covers 124110 gs 124110 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=197) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124110_N197
theorem fallback : checkGen 124110 275 = true := check_of_cover (by decide) level124110
end Q124110
namespace Q124236
def allowed : List Nat := [5, 11, 19, 23, 37, 41, 73, 101]
abbrev gs := gensFor 124236 275 124236
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124236 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 124236 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[5]]
theorem level36 : Covers 124236 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37], [73]]
theorem level252 : Covers 124236 gs 252 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words252 : List (List Nat) := [[11, 23], [5, 101]]
theorem level4284 : Covers 124236 gs 4284 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=3) (words:=words252)
    level252 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4284 : List (List Nat) := [[11, 19, 41]]
theorem level124236 : Covers 124236 gs 124236 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=14) (words:=words4284)
    level4284 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124236 275 = true := check_of_cover (by decide) level124236
end Q124236
namespace Q124320
def allowed : List Nat := [11, 13, 31, 47, 97, 131, 257]
abbrev gs := gensFor 124320 275 124320
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124320 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level32 : Covers 124320 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[257]]
theorem level96 : Covers 124320 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97]]
theorem level480 : Covers 124320 gs 480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words480 : List (List Nat) := [[31, 31], [11, 131]]
theorem level3360 : Covers 124320 gs 3360 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words480)
    level480 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3360 : List (List Nat) := [[11, 13, 47]]
theorem level124320 : Covers 124320 gs 124320 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=37) (words:=words3360)
    level3360 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124320_N37
theorem fallback : checkGen 124320 275 = true := check_of_cover (by decide) level124320
end Q124320
namespace Q124410
def allowed : List Nat := [7, 17, 19, 31, 61, 97, 131, 139, 211]
abbrev gs := gensFor 124410 275 124410
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124410 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 124410 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[17]]
theorem level6 : Covers 124410 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 124410 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level330 : Covers 124410 gs 330 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words330 : List (List Nat) := [[19, 139]]
theorem level4290 : Covers 124410 gs 4290 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words330)
    level330 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4290 : List (List Nat) := [[61, 211], [131, 131], [7, 97, 139]]
theorem level124410 : Covers 124410 gs 124410 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=29) (rounds:=2) (words:=words4290)
    level4290 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124410 275 = true := check_of_cover (by decide) level124410
end Q124410
namespace Q124440
def allowed : List Nat := [7, 11, 41, 53, 73, 241]
abbrev gs := gensFor 124440 275 124440
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124440 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level8 : Covers 124440 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[41]]
theorem level24 : Covers 124440 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level120 : Covers 124440 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level2040 : Covers 124440 gs 2040 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2040 : List (List Nat) := [[7, 11, 53]]
theorem level124440 : Covers 124440 gs 124440 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=61) (words:=words2040)
    level2040 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124440_N61
theorem fallback : checkGen 124440 275 = true := check_of_cover (by decide) level124440
end Q124440
namespace Q124488
def allowed : List Nat := [5, 11, 17, 23, 43, 53, 73, 101, 181]
abbrev gs := gensFor 124488 275 124488
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124488 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [11]]
theorem level8 : Covers 124488 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17], [5, 5]]
theorem level72 : Covers 124488 gs 72 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words72 : List (List Nat) := [[73]]
theorem level504 : Covers 124488 gs 504 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words72)
    level72 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words504 : List (List Nat) := [[5, 101]]
theorem level6552 : Covers 124488 gs 6552 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=5) (words:=words504)
    level504 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6552 : List (List Nat) := [[181, 181], [23, 43, 53]]
theorem level124488 : Covers 124488 gs 124488 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=3) (words:=words6552)
    level6552 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124488 275 = true := check_of_cover (by decide) level124488
end Q124488
namespace Q124530
def allowed : List Nat := [11, 13, 31, 97]
abbrev gs := gensFor 124530 275 124530
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124530 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 124530 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 124530 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 124530 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 124530 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[13, 97]]
theorem level124530 : Covers 124530 gs 124530 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=593) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124530_N593
theorem fallback : checkGen 124530 275 = true := check_of_cover (by decide) level124530
end Q124530
namespace Q124740
def allowed : List Nat := [13, 17, 19, 31, 43, 47, 53, 71, 83, 101, 109, 131, 251]
abbrev gs := gensFor 124740 275 124740
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124740 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[19]]
theorem level4 : Covers 124740 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13, 17]]
theorem level324 : Covers 124740 gs 324 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=81) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q124740_N81
def words324 : List (List Nat) := [[47, 131]]
theorem level1620 : Covers 124740 gs 1620 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words324)
    level324 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1620 : List (List Nat) := [[71, 251], [17, 31, 83]]
theorem level11340 : Covers 124740 gs 11340 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words1620)
    level1620 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words11340 : List (List Nat) := [[43, 47, 101], [53, 53, 109]]
theorem level124740 : Covers 124740 gs 124740 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words11340)
    level11340 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124740 275 = true := check_of_cover (by decide) level124740
end Q124740
namespace Q124950
def allowed : List Nat := [11, 13, 41, 61, 151, 241, 257]
abbrev gs := gensFor 124950 275 124950
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 124950 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 124950 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 124950 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level150 : Covers 124950 gs 150 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=9) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words150 : List (List Nat) := [[151], [11, 41]]
theorem level7350 : Covers 124950 gs 7350 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words150)
    level150 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7350 : List (List Nat) := [[61, 241], [11, 13, 257]]
theorem level124950 : Covers 124950 gs 124950 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=2) (words:=words7350)
    level7350 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 124950 275 = true := check_of_cover (by decide) level124950
end Q124950
namespace Q125160
def allowed : List Nat := [11, 13, 17, 31, 73, 241, 271]
abbrev gs := gensFor 125160 275 125160
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125160 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level8 : Covers 125160 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 125160 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[73]]
theorem level120 : Covers 125160 gs 120 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words120 : List (List Nat) := [[11, 11], [241]]
theorem level840 : Covers 125160 gs 840 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words120)
    level120 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words840 : List (List Nat) := [[31, 271]]
theorem level125160 : Covers 125160 gs 125160 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=149) (words:=words840)
    level840 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125160_N149
theorem fallback : checkGen 125160 275 = true := check_of_cover (by decide) level125160
end Q125160
namespace Q125190
def allowed : List Nat := [7, 11, 19, 31, 37, 151, 181, 271]
abbrev gs := gensFor 125190 275 125190
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125190 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 125190 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [11]]
theorem level18 : Covers 125190 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 125190 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level1170 : Covers 125190 gs 1170 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=3) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words1170 : List (List Nat) := [[31, 151]]
theorem level125190 : Covers 125190 gs 125190 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=107) (words:=words1170)
    level1170 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125190_N107
theorem fallback : checkGen 125190 275 = true := check_of_cover (by decide) level125190
end Q125190
namespace Q125370
def allowed : List Nat := [11, 13, 19, 31, 37, 61, 97, 181, 271]
abbrev gs := gensFor 125370 275 125370
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125370 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 125370 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level18 : Covers 125370 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 125370 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[181], [271]]
theorem level630 : Covers 125370 gs 630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words630 : List (List Nat) := [[13, 97, 31, 61]]
theorem level125370 : Covers 125370 gs 125370 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=199) (words:=words630)
    level630 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125370_N199
theorem fallback : checkGen 125370 275 = true := check_of_cover (by decide) level125370
end Q125370
namespace Q125400
def allowed : List Nat := [7, 13, 17, 23, 29, 41, 73, 199, 269]
abbrev gs := gensFor 125400 275 125400
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125400 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [13]]
theorem level8 : Covers 125400 gs 8 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=8) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words8 : List (List Nat) := [[17]]
theorem level24 : Covers 125400 gs 24 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words8)
    level8 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words24 : List (List Nat) := [[7, 7], [73]]
theorem level600 : Covers 125400 gs 600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=25) (rounds:=5) (words:=words24)
    level24 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words600 : List (List Nat) := [[7, 7, 7, 7], [29, 269]]
theorem level6600 : Covers 125400 gs 6600 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=1) (words:=words600)
    level600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6600 : List (List Nat) := [[7, 23, 41], [199, 199]]
theorem level125400 : Covers 125400 gs 125400 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words6600)
    level6600 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 125400 275 = true := check_of_cover (by decide) level125400
end Q125400
namespace Q125460
def allowed : List Nat := [7, 13, 29, 37, 43, 61, 181]
abbrev gs := gensFor 125460 275 125460
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125460 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 125460 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[13], [29]]
theorem level36 : Covers 125460 gs 36 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words36 : List (List Nat) := [[37]]
theorem level180 : Covers 125460 gs 180 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words36)
    level36 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words180 : List (List Nat) := [[181]]
theorem level3060 : Covers 125460 gs 3060 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words180)
    level180 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words3060 : List (List Nat) := [[7, 43, 61]]
theorem level125460 : Covers 125460 gs 125460 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=41) (words:=words3060)
    level3060 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125460_N41
theorem fallback : checkGen 125460 275 = true := check_of_cover (by decide) level125460
end Q125460
namespace Q125580
def allowed : List Nat := [11, 17, 29, 37, 41, 43, 61, 127, 191]
abbrev gs := gensFor 125580 275 125580
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125580 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 125580 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 125580 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[37]]
theorem level60 : Covers 125580 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level420 : Covers 125580 gs 420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words420 : List (List Nat) := [[29, 29], [41, 41], [11, 191]]
theorem level5460 : Covers 125580 gs 5460 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=1) (words:=words420)
    level420 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words5460 : List (List Nat) := [[43, 127]]
theorem level125580 : Covers 125580 gs 125580 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=23) (rounds:=11) (words:=words5460)
    level5460 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 125580 275 = true := check_of_cover (by decide) level125580
end Q125580
namespace Q125664
def allowed : List Nat := [5, 13, 19, 37, 79, 97, 109, 131, 193, 269]
abbrev gs := gensFor 125664 275 125664
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125664 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[5], [19]]
theorem level32 : Covers 125664 gs 32 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=32) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words32 : List (List Nat) := [[5, 13]]
theorem level96 : Covers 125664 gs 96 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words32)
    level32 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words96 : List (List Nat) := [[97], [193]]
theorem level672 : Covers 125664 gs 672 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=2) (words:=words96)
    level96 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words672 : List (List Nat) := [[5, 269], [37, 109]]
theorem level7392 : Covers 125664 gs 7392 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words672)
    level672 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words7392 : List (List Nat) := [[5, 79, 131]]
theorem level125664 : Covers 125664 gs 125664 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words7392)
    level7392 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 125664 275 = true := check_of_cover (by decide) level125664
end Q125664
namespace Q125730
def allowed : List Nat := [7, 13, 17, 19, 29, 37, 233, 239, 271]
abbrev gs := gensFor 125730 275 125730
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125730 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 125730 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[7], [17]]
theorem level18 : Covers 125730 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level90 : Covers 125730 gs 90 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words90 : List (List Nat) := [[7, 13], [271]]
theorem level990 : Covers 125730 gs 990 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=2) (words:=words90)
    level90 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words990 : List (List Nat) := [[17, 233, 29, 239]]
theorem level125730 : Covers 125730 gs 125730 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=127) (words:=words990)
    level990 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125730_N127
theorem fallback : checkGen 125730 275 = true := check_of_cover (by decide) level125730
end Q125730
namespace Q125790
def allowed : List Nat := [11, 13, 31, 97, 211]
abbrev gs := gensFor 125790 275 125790
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125790 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 125790 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 125790 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 125790 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 125790 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211, 13, 97]]
theorem level125790 : Covers 125790 gs 125790 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=599) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q125790_N599
theorem fallback : checkGen 125790 275 = true := check_of_cover (by decide) level125790
end Q125790
namespace Q125970
def allowed : List Nat := [7, 11, 29, 31, 59, 61, 67, 71, 73, 89, 149, 223]
abbrev gs := gensFor 125970 275 125970
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 125970 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 125970 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 125970 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[7]]
theorem level30 : Covers 125970 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31], [61]]
theorem level390 : Covers 125970 gs 390 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words390 : List (List Nat) := [[11, 71], [7, 223]]
theorem level6630 : Covers 125970 gs 6630 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=4) (words:=words390)
    level390 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6630 : List (List Nat) := [[89, 149], [29, 31, 59], [61, 67, 73]]
theorem level125970 : Covers 125970 gs 125970 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=19) (rounds:=2) (words:=words6630)
    level6630 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 125970 275 = true := check_of_cover (by decide) level125970
end Q125970
namespace Q126000
def allowed : List Nat := [11, 13, 17, 19, 37, 53, 97, 109, 179, 263]
abbrev gs := gensFor 126000 275 126000
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126000 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11], [13]]
theorem level16 : Covers 126000 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[17], [97]]
theorem level144 : Covers 126000 gs 144 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words144 : List (List Nat) := [[37, 109]]
theorem level18000 : Covers 126000 gs 18000 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=125) (words:=words144)
    level144 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q126000_N125
def words18000 : List (List Nat) := [[11, 13, 19, 53], [13, 179, 263]]
theorem level126000 : Covers 126000 gs 126000 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=1) (words:=words18000)
    level18000 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 126000 275 = true := check_of_cover (by decide) level126000
end Q126000
namespace Q126060
def allowed : List Nat := [7, 13, 17, 61, 233]
abbrev gs := gensFor 126060 275 126060
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126060 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7]]
theorem level4 : Covers 126060 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 126060 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 126060 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level660 : Covers 126060 gs 660 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=4) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words660 : List (List Nat) := [[17, 233]]
theorem level126060 : Covers 126060 gs 126060 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=191) (words:=words660)
    level660 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q126060_N191
theorem fallback : checkGen 126060 275 = true := check_of_cover (by decide) level126060
end Q126060
namespace Q126126
def allowed : List Nat := [5, 19, 37, 41, 67, 79, 137, 197]
abbrev gs := gensFor 126126 275 126126
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126126 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 126126 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[5]]
theorem level18 : Covers 126126 gs 18 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=9) (rounds:=2) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words18 : List (List Nat) := [[19], [37]]
theorem level882 : Covers 126126 gs 882 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=49) (rounds:=5) (words:=words18)
    level18 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words882 : List (List Nat) := [[67, 79]]
theorem level9702 : Covers 126126 gs 9702 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=11) (rounds:=5) (words:=words882)
    level882 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words9702 : List (List Nat) := [[197, 197], [19, 41, 137]]
theorem level126126 : Covers 126126 gs 126126 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=13) (rounds:=2) (words:=words9702)
    level9702 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 126126 275 = true := check_of_cover (by decide) level126126
end Q126126
namespace Q126210
def allowed : List Nat := [11, 13, 31, 97, 211]
abbrev gs := gensFor 126210 275 126210
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126210 gs 1 := initial_cover _ _
def words1 : List (List Nat) := []
theorem level2 : Covers 126210 gs 2 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=2) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words2 : List (List Nat) := [[11]]
theorem level6 : Covers 126210 gs 6 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words2)
    level2 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words6 : List (List Nat) := [[13]]
theorem level30 : Covers 126210 gs 30 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words6)
    level6 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words30 : List (List Nat) := [[31]]
theorem level210 : Covers 126210 gs 210 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=7) (rounds:=3) (words:=words30)
    level30 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words210 : List (List Nat) := [[211, 13, 97]]
theorem level126210 : Covers 126210 gs 126210 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=601) (words:=words210)
    level210 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q126210_N601
theorem fallback : checkGen 126210 275 = true := check_of_cover (by decide) level126210
end Q126210
namespace Q126420
def allowed : List Nat := [11, 13, 17, 19, 61, 67, 97, 173]
abbrev gs := gensFor 126420 275 126420
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126420 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[11]]
theorem level4 : Covers 126420 gs 4 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=4) (rounds:=1) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4 : List (List Nat) := [[17]]
theorem level12 : Covers 126420 gs 12 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words4)
    level4 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words12 : List (List Nat) := [[13]]
theorem level60 : Covers 126420 gs 60 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words12)
    level12 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words60 : List (List Nat) := [[61]]
theorem level2940 : Covers 126420 gs 2940 :=
  FM06.Chunk0.CRT.lift_from_reaches (n:=49) (words:=words60)
    level60 ok (by decide) (by decide) (by decide) (by decide +kernel) FM06.OrderWitness.reaches_Q126420_N49
def words2940 : List (List Nat) := [[17, 173], [19, 67, 97]]
theorem level126420 : Covers 126420 gs 126420 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=43) (rounds:=4) (words:=words2940)
    level2940 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 126420 275 = true := check_of_cover (by decide) level126420
end Q126420
namespace Q126480
def allowed : List Nat := [7, 11, 53, 97, 113, 151, 193, 241]
abbrev gs := gensFor 126480 275 126480
theorem ok : allowed ⊆ gs :=
  FM06.Chunk0.CRT.permitted (by decide) (by decide +kernel)
theorem level1 : Covers 126480 gs 1 := initial_cover _ _
def words1 : List (List Nat) := [[7], [11]]
theorem level16 : Covers 126480 gs 16 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=16) (rounds:=2) (words:=words1)
    level1 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words16 : List (List Nat) := [[113]]
theorem level48 : Covers 126480 gs 48 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=3) (rounds:=1) (words:=words16)
    level16 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words48 : List (List Nat) := [[7, 7], [97]]
theorem level240 : Covers 126480 gs 240 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=5) (rounds:=1) (words:=words48)
    level48 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words240 : List (List Nat) := [[241]]
theorem level4080 : Covers 126480 gs 4080 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=17) (rounds:=8) (words:=words240)
    level240 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def words4080 : List (List Nat) := [[7, 11, 53], [7, 151, 193]]
theorem level126480 : Covers 126480 gs 126480 :=
  FM06.Chunk0.CRT.enlarge_with_mask (n:=31) (rounds:=3) (words:=words4080)
    level4080 ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem fallback : checkGen 126480 275 = true := check_of_cover (by decide) level126480
end Q126480
end FM06.Lower.C0.Chunk0Dense
