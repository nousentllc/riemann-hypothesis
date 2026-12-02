import Chunk0EvenOrder

namespace FM06.RemainingEven
open Ankeny.Checker FM06.Chunk0.CRT
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

private theorem card64 : Nat.card (ZMod 64)ˣ = 2 * 2 ^ (3 + 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (5 + 1)) = 2 * 2 ^ (3 + 1)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  decide

private theorem card128 : Nat.card (ZMod 128)ˣ = 2 * 2 ^ (4 + 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (6 + 1)) = 2 * 2 ^ (4 + 1)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  decide

private theorem card256 : Nat.card (ZMod 256)ˣ = 2 * 2 ^ (5 + 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (7 + 1)) = 2 * 2 ^ (5 + 1)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  decide

private theorem card512 : Nat.card (ZMod 512)ˣ = 2 * 2 ^ (6 + 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (8 + 1)) = 2 * 2 ^ (6 + 1)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  decide

theorem reaches_Q147840_N128 : reachesAll 128 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q147840_N128

theorem reaches_Q174720_N128 : reachesAll 128 [125, 11] = true :=
  reaches_of_half_order_tests (a := 125) (b := 11) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q174720_N128

theorem reaches_Q192192_N64 : reachesAll 64 [5, 19] = true :=
  reaches_of_half_order_tests (a := 5) (b := 19) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q192192_N64

theorem reaches_Q221760_N64 : reachesAll 64 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q221760_N64

theorem reaches_Q228480_N128 : reachesAll 128 [13, 11] = true :=
  reaches_of_half_order_tests (a := 13) (b := 11) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q228480_N128

theorem reaches_Q255360_N128 : reachesAll 128 [13, 11] = true :=
  reaches_of_half_order_tests (a := 13) (b := 11) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q255360_N128

theorem reaches_Q262080_N64 : reachesAll 64 [61, 11] = true :=
  reaches_of_half_order_tests (a := 61) (b := 11) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q262080_N64

theorem reaches_Q274560_N128 : reachesAll 128 [5, 7] = true :=
  reaches_of_half_order_tests (a := 5) (b := 7) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q274560_N128

theorem reaches_Q295680_N256 : reachesAll 256 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card256 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q295680_N256

theorem reaches_Q309120_N128 : reachesAll 128 [13, 11] = true :=
  reaches_of_half_order_tests (a := 13) (b := 11) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q309120_N128

theorem reaches_Q349440_N256 : reachesAll 256 [253, 11] = true :=
  reaches_of_half_order_tests (a := 253) (b := 11) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card256 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q349440_N256

theorem reaches_Q369600_N64 : reachesAll 64 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q369600_N64

theorem reaches_Q436800_N64 : reachesAll 64 [61, 11] = true :=
  reaches_of_half_order_tests (a := 61) (b := 11) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q436800_N64

theorem reaches_Q443520_N128 : reachesAll 128 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q443520_N128

theorem reaches_Q456960_N256 : reachesAll 256 [13, 11] = true :=
  reaches_of_half_order_tests (a := 13) (b := 11) (k := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card256 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q456960_N256

theorem reaches_Q517440_N64 : reachesAll 64 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card64 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q517440_N64

theorem reaches_Q524160_N128 : reachesAll 128 [125, 11] = true :=
  reaches_of_half_order_tests (a := 125) (b := 11) (k := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card128 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q524160_N128

theorem reaches_Q591360_N512 : reachesAll 512 [13, 19] = true :=
  reaches_of_half_order_tests (a := 13) (b := 19) (k := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) card512 (by decide +kernel) (by decide +kernel)
#print axioms reaches_Q591360_N512

end FM06.RemainingEven
