import Mathlib
import BFSComplete

/-!
# A bounded bitmask closure checker for the pinned BFS (`reachesAll`)

`maskOK q gs n` sweeps `n` times over `0 ≤ i < q`; whenever bit `i` of the mask is set it sets
bit `i * g % q` for every `g ∈ gs`. All mask operations are `Nat` bit operations (`|||`, `<<<`,
`>>>`, `&&&`), which the kernel evaluates with GMP. Soundness is the closure statement consumed by
`FM06.Search.reaches_of_closed`; nothing about the pinned `bfs` needs to be re-evaluated.
-/

namespace FM06.Chunk0
open Ankeny.Checker

def addBit (S t : Nat) : Nat := S ||| (1 <<< t)

def stepI (q : Nat) (gs : List Nat) (S i : Nat) : Nat :=
  if S.testBit i then gs.foldl (fun S g => addBit S (i * g % q)) S else S

def sweep (q : Nat) (gs : List Nat) (S : Nat) : Nat := (List.range q).foldl (stepI q gs) S

def closeN (q : Nat) (gs : List Nat) : Nat → Nat → Nat
  | 0, S => S
  | n + 1, S => closeN q gs n (sweep q gs S)

def coversUnits (q S : Nat) : Bool := (List.range q).all fun i => Nat.gcd i q != 1 || S.testBit i

/-- Start from the mask `2 = {1}`, sweep `n` times, and check every unit residue is marked. -/
def maskOK (q : Nat) (gs : List Nat) (n : Nat) : Bool := coversUnits q (closeN q gs n 2)

theorem testBit_addBit (S t i : Nat) : (addBit S t).testBit i = (S.testBit i || decide (i = t)) := by
  unfold addBit
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : i = t
  · subst h; simp
  · simp [h, Ne.symm h]

section
variable {q : Nat} {gs : List Nat} {P : Nat → Prop}

def Good (P : Nat → Prop) (S : Nat) : Prop := ∀ i, S.testBit i = true → P i

theorem good_fold (mul : ∀ i, P i → ∀ g ∈ gs, P (i * g % q)) (i : Nat) (hi : P i) :
    ∀ (hs : List Nat), hs ⊆ gs → ∀ S, Good P S → Good P (hs.foldl (fun S g => addBit S (i * g % q)) S)
  | [], _, S, h => h
  | g :: hs, sub, S, h => by
    refine good_fold mul i hi hs (fun x hx => sub (List.mem_cons_of_mem _ hx)) _ ?_
    intro j hj
    rw [testBit_addBit] at hj
    rcases Bool.or_eq_true_iff.mp hj with hj | hj
    · exact h j hj
    · rw [of_decide_eq_true hj]; exact mul i hi g (sub List.mem_cons_self)

theorem good_step (mul : ∀ i, P i → ∀ g ∈ gs, P (i * g % q)) (S i : Nat) (h : Good P S) :
    Good P (stepI q gs S i) := by
  unfold stepI
  split
  · exact good_fold mul i (h i (by assumption)) gs (fun _ h => h) S h
  · exact h

theorem good_sweep (mul : ∀ i, P i → ∀ g ∈ gs, P (i * g % q)) (S : Nat) (h : Good P S) :
    Good P (sweep q gs S) := by
  unfold sweep
  generalize List.range q = l
  induction l generalizing S with
  | nil => exact h
  | cons i l ih => exact ih _ (good_step mul S i h)

theorem good_closeN (mul : ∀ i, P i → ∀ g ∈ gs, P (i * g % q)) :
    ∀ n S, Good P S → Good P (closeN q gs n S)
  | 0, _, h => h
  | n + 1, S, h => good_closeN mul n _ (good_sweep mul S h)

theorem maskOK_closed (n : Nat) (h : maskOK q gs n = true) :
    ∀ P : Nat → Prop, P 1 → (∀ i, P i → ∀ g ∈ gs, P (i * g % q)) →
      ∀ i, i < q → Nat.Coprime i q → P i := by
  intro P one mul i hi hc
  have g0 : Good P 2 := by
    intro j hj
    have : j = 1 := by
      rcases j with _ | _ | j
      · simp at hj
      · rfl
      · simp [Nat.testBit_succ] at hj
    exact this ▸ one
  have cov := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hc.gcd_eq_one, not_true_eq_false, false_or] at cov
  exact good_closeN mul n 2 g0 i cov
end

theorem reachesAll_of_maskOK {q : Nat} (hq : 1 < q) (gs : List Nat) (n : Nat)
    (h : maskOK q gs n = true) : reachesAll q gs = true :=
  FM06.Search.reaches_of_closed hq (maskOK_closed n h)

end FM06.Chunk0
