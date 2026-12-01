import LLS.Bach2.Sound
namespace W03Uniform
open Finset LLS.Check
def firstNine : Fin 9 → Nat := ![2,3,5,7,11,13,17,19,23]
theorem at_most_eight {q : Nat} (hq : 0 < q) (hmax : q < 2^27) : q.primeFactors.card ≤ 8 := by
  by_contra! hc
  have hk : 9 ≤ q.primeFactors.card := hc
  let f := q.primeFactors.orderEmbOfCardLe hk
  have mem (i : Fin 9) : f i ∈ q.primeFactors := q.primeFactors.orderEmbOfCardLe_mem hk i
  have prime (i : Fin 9) := Nat.prime_of_mem_primeFactors (mem i)
  have h0 : 2 ≤ f 0 := (prime 0).two_le
  have h1 : 3 ≤ f 1 := by
    have grow : f 0 < f 1 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 3, 2 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 1, bad⟩ (by change 2 < f 1; omega) (prime _)
  have h2 : 5 ≤ f 2 := by
    have grow : f 1 < f 2 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 5, 3 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 2, bad⟩ (by change 3 < f 2; omega) (prime _)
  have h3 : 7 ≤ f 3 := by
    have grow : f 2 < f 3 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 7, 5 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 3, bad⟩ (by change 5 < f 3; omega) (prime _)
  have h4 : 11 ≤ f 4 := by
    have grow : f 3 < f 4 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 11, 7 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 4, bad⟩ (by change 7 < f 4; omega) (prime _)
  have h5 : 13 ≤ f 5 := by
    have grow : f 4 < f 5 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 13, 11 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 5, bad⟩ (by change 11 < f 5; omega) (prime _)
  have h6 : 17 ≤ f 6 := by
    have grow : f 5 < f 6 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 17, 13 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 6, bad⟩ (by change 13 < f 6; omega) (prime _)
  have h7 : 19 ≤ f 7 := by
    have grow : f 6 < f 7 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 19, 17 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 7, bad⟩ (by change 17 < f 7; omega) (prime _)
  have h8 : 23 ≤ f 8 := by
    have grow : f 7 < f 8 := f.strictMono (by decide)
    by_contra! bad
    have gap : ∀ t : Fin 23, 19 < t.val → ¬ t.val.Prime := by decide +kernel
    exact gap ⟨f 8, bad⟩ (by change 19 < f 8; omega) (prime _)
  have each (j : Fin 9) : firstNine j ≤ f j := by
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
  have lower := Finset.prod_le_prod (s := Finset.univ) (fun i _ => each i)
  have product : (∏ i : Fin 9, firstNine i) = 223092870 := by decide +kernel
  rw [product] at lower
  have inc : Finset.univ.map f.toEmbedding ⊆ q.primeFactors := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact mem i
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun n : Nat => n) inc
  rw [Finset.prod_map] at dv
  have bound : (∏ i : Fin 9, f i) ≤ q := Nat.le_of_dvd hq (dvd_trans dv q.prod_primeFactors_dvd)
  omega
end W03Uniform
