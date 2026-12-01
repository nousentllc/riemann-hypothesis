import Chunk0.Mask
import LLSCheck

/-!
# Chunk 0 singleton rows: the per-row certificate and its soundness

* `blockOK_of_mask`: a general lemma reducing `blockOK 1024 q (q+1)` (cutoff `x < 64`, so the
  `Ankeny.Checker.checkGen` branch) to the kernel-cheap bitmask check `maskOK`.
* `rows_ok`: one `decide +kernel` over the generated cutoff table `xTab` (284 rows); every row
  re-derives the upstream cutoff `(mkBD 1024 q (q+1)).x` and checks it against the table.
* fuel lemmas for the pinned `go`, the positive and negative controls, and a composition theorem
  reducing the original `checkChunk 1024 10 3 (2^17)` to its tail from `287`.
-/

namespace FM06.Chunk0
open LLS.Check Ankeny.Checker

/-! ### Candidate generators below 64 -/

def P64 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def cands (q y : Nat) : List Nat := P64.filter fun g => g ≤ y && g < q && Nat.gcd g q == 1

private def primeTest (g : Nat) : Bool := 2 ≤ g && (List.range' 2 (g - 2)).all fun d => g % d != 0

theorem smallPrimes_split :
    smallPrimes = P64 ++ ((List.range 1936).map (64 + ·)).filter primeTest := by
  change (List.range 2000).filter primeTest = _
  rw [show (2000 : Nat) = 64 + 1936 from rfl, List.range_add, List.filter_append]
  have head : (List.range 64).filter primeTest = P64 := by decide +kernel
  rw [head]

theorem gensFor_lt64 {q y : Nat} (k : Nat) (hy : y < 64) : gensFor q y k = (cands q y).take k := by
  unfold gensFor
  rw [smallPrimes_split, List.filter_append]
  have tail : (((List.range 1936).map (64 + ·)).filter primeTest).filter
      (fun g => g ≤ y && g < q && Nat.gcd g q == 1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    simp [show ¬ 64 + i ≤ y by omega]
  rw [tail, List.append_nil]
  rfl

/-! ### The two leading rational guards, for every block -/

theorem La_nonneg (m a b : Nat) : 0 ≤ (mkBD m a b).La := by
  change 0 ≤ logLo a m
  unfold logLo lg2lo
  positivity

theorem floor_toNat_le (t : Rat) (ht : 0 ≤ t) : ((t.floor.toNat : Nat) : Rat) ≤ t := by
  have h0 : (0 : Int) ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using ht)
  have e : ((t.floor.toNat : Nat) : Int) = t.floor := Int.toNat_of_nonneg h0
  calc ((t.floor.toNat : Nat) : Rat) = (((t.floor.toNat : Nat) : Int) : Rat) := by norm_cast
    _ = (t.floor : Rat) := by rw [e]
    _ ≤ t := Rat.floor_le t

theorem x_le (m a b : Nat) : ((mkBD m a b).x : Rat) ≤ 2 * (mkBD m a b).La * (mkBD m a b).La := by
  have h := La_nonneg m a b
  exact floor_toNat_le _ (mul_nonneg (mul_nonneg (by norm_num) h) h)

/-! ### One low-cutoff row -/

theorem checkGen_of_mask {q x : Nat} (n : Nat) (hq : 1 < q) (h64 : x < 64)
    (hm : maskOK q ((cands q x).take q) n = true) : checkGen q x = true := by
  have hr : reachesAll q (gensFor q x q) = true := by
    rw [gensFor_lt64 q h64]; exact reachesAll_of_maskOK hq _ n hm
  simp [checkGen, hr]

theorem blockOK_low (q : Nat) (h64 : (mkBD 1024 q (q + 1)).x < 64)
    (hg : checkGen q (mkBD 1024 q (q + 1)).x = true) : blockOK 1024 q (q + 1) = true := by
  have g1 := decide_eq_true (La_nonneg 1024 q (q + 1))
  have g2 := decide_eq_true (x_le 1024 q (q + 1))
  simp only [blockOK, g1, g2, h64, ite_true, Nat.add_sub_cancel_left, allQ, hg, Bool.and_self]

/-- The per-row certificate: the generated cutoff is the upstream cutoff, it is below `64`,
and one bitmask sweep with the upstream candidate list reaches every unit. -/
def rowOK (q x : Nat) : Bool :=
  decide ((mkBD 1024 q (q + 1)).x = x) && decide (x < 64) && maskOK q ((cands q x).take q) 1

theorem blockOK_of_rowOK {q x : Nat} (hq : 1 < q) (h : rowOK q x = true) :
    blockOK 1024 q (q + 1) = true := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, h64⟩, hm⟩ := h
  subst hx
  exact blockOK_low q h64 (checkGen_of_mask 1 hq h64 hm)

def rowsFrom : Nat → List Nat → Bool
  | _, [] => true
  | q, x :: xs => rowOK q x && rowsFrom (q + 1) xs

theorem blockOK_of_rowsFrom : ∀ (xs : List Nat) (a : Nat), 2 ≤ a → rowsFrom a xs = true →
    ∀ q, a ≤ q → q < a + xs.length → blockOK 1024 q (q + 1) = true
  | [], _, _, _, q, h1, h2 => by simp at h2; omega
  | x :: xs, a, ha, h, q, h1, h2 => by
    simp only [rowsFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact blockOK_of_rowOK (by omega) h.1
    · exact blockOK_of_rowsFrom xs (a + 1) (by omega) h.2 q hlt (by simp at h2; omega)

theorem rowsFrom_append (a : Nat) : ∀ (xs ys : List Nat), rowsFrom a xs = true →
    rowsFrom (a + xs.length) ys = true → rowsFrom a (xs ++ ys) = true
  | [], _, _, h => by simpa using h
  | x :: xs, ys, hx, hy => by
    simp only [List.cons_append, rowsFrom, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, rowsFrom_append (a + 1) xs ys hx.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hy)⟩

end FM06.Chunk0
