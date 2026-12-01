import Chunk0CRT
import OrderPrimitive

namespace FM06.Chunk0.CRT
open Ankeny.Checker FM06.Search FM06.OrderWitness

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

private theorem order2401 : Nat.card (ZMod 2401)ˣ = 2058 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (7 ^ (3 + 1 : Nat)) = 2058
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7)]
  decide

private theorem order2197 : Nat.card (ZMod 2197)ˣ = 2028 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (13 ^ (2 + 1 : Nat)) = 2028
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
  decide

theorem reach2401 : reachesAll 2401 [61] = true := by
  apply reaches_of_primitive_tests (a := 61) (by decide) (by decide) (by decide)
  rw [order2401]
  intro p hp hd
  have expanded : p ∣ 2 * (3 * (7 * (7 * 7))) := hd
  have factors : p = 2 ∨ p = 3 ∨ p = 7 := by
    simp only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7))] at expanded
    tauto
  rcases factors with rfl | rfl | rfl <;> decide +kernel

theorem reach2197 : reachesAll 2197 [1891] = true := by
  apply reaches_of_primitive_tests (a := 1891) (by decide) (by decide) (by decide)
  rw [order2197]
  intro p hp hd
  have expanded : p ∣ 2 * (2 * (3 * (13 * 13))) := hd
  have factors : p = 2 ∨ p = 3 ∨ p = 13 := by
    simp only [hp.dvd_mul, (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13))] at expanded
    tauto
  rcases factors with rfl | rfl | rfl <;> decide +kernel

private theorem lift_primitive {q m n : Nat} {gs allowed : List Nat} {words : List (List Nat)}
    (old : Covers q gs m) (sub : allowed ⊆ gs) (dn : n ∣ q) (hn : 1 < n)
    (cop : m.Coprime n) (valid : wordsOK q m allowed words = true)
    (coverage : reachesAll n (words.map fun w => w.prod % n) = true) :
    Covers q gs (m*n) := by
  apply enlarge_seeds old sub dn hn cop (ws := words)
  change (wordsOK q m allowed words && reachesAll n (words.map fun w => w.prod % n)) = true
  exact Bool.and_eq_true_iff.mpr ⟨valid, coverage⟩

theorem q72030 : checkGen 72030 250 = true := by
  let gs := gensFor 72030 250 72030
  let allowed := [11, 13, 61]
  have ok : allowed ⊆ gs := permitted (by decide) (by decide +kernel)
  have one : Covers 72030 gs 1 := initial_cover _ _
  have two : Covers 72030 gs 2 := enlarge_with_mask (n := 2) (rounds := 1) (words := [])
    one ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have six : Covers 72030 gs 6 := enlarge_with_mask (n := 3) (rounds := 1) (words := [[11]])
    two ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have thirty : Covers 72030 gs 30 := enlarge_with_mask (n := 5) (rounds := 4) (words := [[13]])
    six ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact check_of_cover (by decide) (lift_primitive (n := 2401) (words := [[61]])
    thirty ok (by decide) (by decide) (by decide) (by decide +kernel) reach2401)

theorem q65910 : checkGen 65910 246 = true := by
  let gs := gensFor 65910 246 65910
  let allowed := [7, 11, 31, 61]
  have ok : allowed ⊆ gs := permitted (by decide) (by decide +kernel)
  have one : Covers 65910 gs 1 := initial_cover _ _
  have two : Covers 65910 gs 2 := enlarge_with_mask (n := 2) (rounds := 1) (words := [])
    one ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have six : Covers 65910 gs 6 := enlarge_with_mask (n := 3) (rounds := 1) (words := [[11]])
    two ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have thirty : Covers 65910 gs 30 := enlarge_with_mask (n := 5) (rounds := 4) (words := [[7]])
    six ok (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact check_of_cover (by decide) (lift_primitive (n := 2197) (words := [[31, 61]])
    thirty ok (by decide) (by decide) (by decide) (by decide +kernel) reach2197)

#print axioms reach2401
#print axioms reach2197
#print axioms q72030
#print axioms q65910
end FM06.Chunk0.CRT
