import PrimeTable
namespace FM06.Dyadic
open LLS.Check
abbrev Row := Nat × Nat

-- A row supplies the floor and logarithm bin. The kernel checks both witnesses.
def valid (i : Nat) (row : Row) : Bool :=
  let x := row.1
  let e := row.2
  let d := witness i (i+1) x e
  decide ((2*low i*low i).floor.toNat = x) && decide (NP ≤ x) &&
  decide (x^MP ≠ 0) && decide (2^e ≤ x^MP) && decide (x^MP < 2^(e+1)) &&
  decide (0 ≤ d.La) && decide ((x : Rat) ≤ 2*d.La*d.La) && decide (64 ≤ x) &&
  sideOK d && staticTab d && decide (0 < marginTab d)

theorem valid_block {i : Nat} {row : Row} (h : valid i row = true) :
    blockOK 64 (2^i) (2^(i+1)) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hn⟩,hnz⟩,hlo⟩,hhi⟩,ha⟩,hbound⟩,h64⟩,hs⟩,ht⟩,hm⟩ := h
  have hp := (point_eq i (i+1)).trans
    (point_witness hx (Nat.not_lt.mpr hn) (certify_bit hnz hlo hhi) (i+1))
  apply W03Uniform.via_uniform hp ha hbound (Nat.not_lt.mpr h64) hs
  rw [test_eq]
  change (static _ && decide (0 < margin _)) = true
  rw [static_tab, margin_tab, ht]
  simpa using hm

def walk : Nat → List Row → Bool
  | _, [] => true
  | i, r::rs => valid i r && walk (i+1) rs

abbrev Span (a b : Nat) := ∀ i, a ≤ i → i < b → blockOK 64 (2^i) (2^(i+1)) = true

theorem walk_sound (a : Nat) (xs : List Row) (h : walk a xs = true) : Span a (a+xs.length) := by
  induction xs generalizing a with
  | nil => intro i lo hi; simp at hi; omega
  | cons r rs ih =>
    simp only [walk, Bool.and_eq_true] at h
    intro i hl hu
    by_cases eq : i = a
    · subst i; exact valid_block h.1
    · simp only [List.length_cons] at hu
      exact ih (a+1) h.2 i (by omega) (by omega)

theorem merge {a b c : Nat} (p : Span a b) (s : Span b c) : Span a c := by
  intro i lo hi
  rcases lt_or_ge i b with h | h
  · exact p i lo h
  · exact s i h hi

theorem dyadic_go (n k fuel : Nat) (hf : n < fuel) (h : Span k (k+n)) :
    go 64 0 (2^(k+n)) fuel (2^k) = true := by
  induction n generalizing k fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [go]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have lt : 2^k < (2^(k+(n+1)) : Nat) := Nat.pow_lt_pow_right (by decide) (by omega)
      have le : 2^(k+1) ≤ (2^(k+(n+1)) : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
      have step : 2^k + max 1 ((2^k : Nat) >>> 0) = 2^(k+1) := by
        simp [pow_succ, Nat.mul_two, Nat.one_le_two_pow]
      rw [go, if_neg (Nat.not_le.mpr lt), step, min_eq_right le, Bool.and_eq_true]
      refine ⟨h k (by omega) (by omega), ?_⟩
      have he : k+(n+1) = (k+1)+n := by omega
      rw [he]
      exact ih (k+1) f (by omega) (fun i lo hi => h i (by omega) (by omega))

end FM06.Dyadic
