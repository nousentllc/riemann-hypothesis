import Sound13
namespace FM06.C13
open LLS.Check

abbrev hi : Nat := 2^100
abbrev edge (a b : Nat) := blockOK 1024 a b = true

inductive Route (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | nil (a : Nat) : Route P a a 0
  | step {a b z n} : a < hi → b = min hi (a + max 1 (a >>> 4)) →
      P a b → Route P b z n → Route P a z (n+1)

theorem fromWalk {a b : Nat} (xs : List Row) (h : walk a b xs = true) :
    Route UniformBlock a b xs.length := by
  induction xs generalizing a with
  | nil =>
    have e : a=b := of_decide_eq_true h
    subst b
    exact .nil a
  | cons r rs ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .step h.1.1.1 h.1.1.2 (valid_sound h.1.2) (ih h.2)

theorem join {P : Nat → Nat → Prop} {a b c n k : Nat} (u : Route P a b n) (v : Route P b c k) :
    Route P a c (k+n) := by
  induction u with
  | nil => exact v
  | step ha hb hp _ ih => exact .step ha hb hp (ih v)

theorem project {a b n : Nat} (h : Route UniformBlock a b n) : Route edge a b n := by
  induction h with
  | nil => exact .nil _
  | step ha hb hp _ ih => exact .step ha hb hp.2 ih

private theorem go_route {a z n : Nat} (h : Route edge a z n) (ez : z=hi)
    (fuel : Nat) (hf : n < fuel) : go 1024 4 hi fuel a = true := by
  induction h generalizing fuel with
  | nil a =>
    subst a
    cases fuel with
    | zero => omega
    | succ f => simp [go]
  | step ha hb hp _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [go, if_neg (Nat.not_le.mpr ha), ← hb, Bool.and_eq_true]
      exact ⟨hp,ih ez f (by omega)⟩

theorem chunk_route {a n : Nat} (h : Route edge a hi n)
    (ha : 3 ≤ a) (hlen : n < hi-a) : checkChunk 1024 4 a hi = true := by
  unfold checkChunk
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨ha,by decide⟩,go_route h rfl _ hlen⟩
end FM06.C13
