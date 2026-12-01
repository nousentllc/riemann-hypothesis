import BoundedTable

namespace W03Analytic.Block287
open LLS.Check
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def primeWitness : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
def weightWitness : List (Nat × Nat) := [(2,186343465160), (3,115605633356), (5,74197476376), (7,62129580983), (11,48637868116), (13,44353025275), (17,38174005739), (19,35847264981), (23,32146447010), (29,28117273563), (31,27044305912), (37,24372432691), (41,22930699954), (43,22288175741), (47,21129915401), (53,19646950672), (59,18400921031), (61,18026176823)]
def dataWitness : BD := ⟨64, (8 / 1 : Rat), (8388609 / 1048576 : Rat), (20794415409 / 5000000000 : Rat), (133105919563 / 32000000000 : Rat), (1448677606827 / 256000000000 : Rat), (906181634649 / 160000000000 : Rat), (6791030019429924615674229016012428443 / 2601851040879626051862528000000000000 : Rat)⟩

theorem prime_table : primesL.filter (fun p => decide (p ≤ 64)) = primeWitness := by
  rw [primes_bounded 64 (by decide)]
  decide +kernel

theorem cesaro : cesLo 64 = (6791030019429924615674229016012428443 / 2601851040879626051862528000000000000 : Rat) := by
  rw [ces_cut, prime_table]
  decide +kernel

theorem threshold : (2 * logLo 287 1024 * logLo 287 1024).floor.toNat = 64 := by decide +kernel

theorem data_eq : mkBD 1024 287 288 = dataWitness := by
  unfold mkBD
  simp only [threshold, show 64 < NP by decide, ite_true, cesaro]
  unfold dataWitness
  congr 1 <;> decide +kernel

theorem weight_table_ok : wListOK dataWitness = true := by
  unfold wListOK
  change ((primesL.filter (fun p => decide (p ≤ 64))).all _) = true
  rw [prime_table]
  decide +kernel

theorem weights_eq : wList dataWitness = weightWitness := by
  unfold wList
  change (primesL.filter (fun p => decide (p ≤ 64))).map _ = weightWitness
  rw [prime_table]
  decide +kernel

theorem budget_eq : (Bq dataWitness * (SC : Rat)).floor.toNat = 231672942818 := by decide +kernel

theorem block_ok : blockOK 1024 287 288 = true := by
  apply via_divisors 287 288 dataWitness 231672942818 weightWitness data_eq
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact weight_table_ok
  · exact budget_eq
  · decide +kernel
  · exact weights_eq
  · decide +kernel

#print axioms block_ok
end W03Analytic.Block287
