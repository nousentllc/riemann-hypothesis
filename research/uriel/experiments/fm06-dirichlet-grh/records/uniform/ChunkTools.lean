import LLSCheck
namespace W03Uniform
open LLS.Check

abbrev BlockList := List (Nat × Nat)
def accepted (m : Nat) (xs : BlockList) := ∀ p ∈ xs, blockOK m p.1 p.2 = true

def linked (w hi a : Nat) : BlockList → Bool
  | [] => decide (a = hi)
  | (u,v)::rest => decide (a < hi) && decide (u = a) &&
      decide (v = min hi (a + max 1 (a >>> w))) && linked w hi v rest

theorem go_of_linked (m w hi : Nat) (xs : BlockList) (a fuel : Nat)
    (hs : linked w hi a xs = true) (hc : accepted m xs) (hf : xs.length < fuel) :
    go m w hi fuel a = true := by
  induction xs generalizing a fuel with
  | nil =>
    have e : a = hi := of_decide_eq_true hs
    subst a
    cases fuel with
    | zero => simp at hf
    | succ _ => simp [go]
  | cons p rest ih =>
    obtain ⟨u,v⟩ := p
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨ha, hu⟩, hv⟩, hrest⟩ := hs
    subst u
    subst v
    cases fuel with
    | zero => omega
    | succ f =>
      rw [go]
      simp only [Nat.not_le.mpr ha, ite_false, Bool.and_eq_true]
      refine ⟨hc (a, min hi (a + max 1 (a >>> w))) List.mem_cons_self, ih _ _ hrest ?_ ?_⟩
      · intro p hp
        exact hc p (List.mem_cons_of_mem _ hp)
      · simpa using hf

theorem chunk_of_linked (m w lo hi : Nat) (xs : BlockList)
    (hlo : 3 ≤ lo) (hm : 1 ≤ m) (hs : linked w hi lo xs = true)
    (hc : accepted m xs) (hlen : xs.length < hi-lo) :
    checkChunk m w lo hi = true := by
  unfold checkChunk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlo,hm⟩,go_of_linked m w hi xs lo _ hs hc hlen⟩
end W03Uniform
