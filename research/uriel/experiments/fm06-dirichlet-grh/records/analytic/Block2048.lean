import BoundedTable

namespace W03Analytic.Block2048
open LLS.Check
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def primeWitness : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
def weightWitness : List (Nat × Nat) := [(2,230533052288), (3,146633308328), (5,92922031848), (7,78600781877), (11,62557214818), (13,57450636547), (17,50072204153), (19,47288140971), (23,42851372765), (29,38006232263), (31,36712594126), (37,33484090501), (41,31736770009), (43,30956824145), (47,29548474724), (53,27740227243), (59,26216223568), (61,25756709998), (67,24509147789), (71,23764649857), (73,23415856074), (79,22448500381), (83,21862578823), (89,21058556413), (97,20103678482), (101,19667892315), (103,19462302782), (107,19061733480), (109,18871451304), (113,18504785448)]
def dataWitness : BD := ⟨116, (11293509 / 1048576 : Rat), (5646755 / 524288 : Rat), (24336397500333 / 5120000000000 : Rat), (760620726681 / 160000000000 : Rat), (76246189833 / 10000000000 : Rat), (610077823351 / 80000000000 : Rat), (104939517680950899723985241515728847778608748058586037825357 / 32869565521641210729026814124436891598422575872000000000000 : Rat)⟩

theorem prime_table : primesL.filter (fun p => decide (p ≤ 116)) = primeWitness := by
  rw [primes_bounded 116 (by decide)]
  decide +kernel

theorem cesaro : cesLo 116 = (104939517680950899723985241515728847778608748058586037825357 / 32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [ces_cut, prime_table]
  decide +kernel

theorem threshold : (2 * logLo 2048 1024 * logLo 2048 1024).floor.toNat = 116 := by decide +kernel

theorem data_eq : mkBD 1024 2048 2050 = dataWitness := by
  unfold mkBD
  simp only [threshold, show 116 < NP by decide, ite_true, cesaro]
  unfold dataWitness
  congr 1 <;> decide +kernel

theorem weight_table_ok : wListOK dataWitness = true := by
  unfold wListOK
  change ((primesL.filter (fun p => decide (p ≤ 116))).all _) = true
  rw [prime_table]
  decide +kernel

theorem weights_eq : wList dataWitness = weightWitness := by
  unfold wList
  change (primesL.filter (fun p => decide (p ≤ 116))).map _ = weightWitness
  rw [prime_table]
  decide +kernel

theorem budget_eq : (Bq dataWitness * (SC : Rat)).floor.toNat = 379750314557 := by decide +kernel

theorem block_ok : blockOK 1024 2048 2050 = true := by
  apply via_divisors 2048 2050 dataWitness 379750314557 weightWitness data_eq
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
end W03Analytic.Block2048
