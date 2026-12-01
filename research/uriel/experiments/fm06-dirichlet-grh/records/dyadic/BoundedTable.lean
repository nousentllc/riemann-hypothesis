import LLSCheck

namespace W03Analytic
open LLS.Check

/-- The cutoff can be applied before evaluating primality on the unused table suffix. -/
theorem primes_bounded (x : Nat) (hx : x + 1 ≤ NP) :
    primesL.filter (fun p => decide (p ≤ x)) =
      (List.range (x + 1)).filter (fun p => decide (p ≤ x) && isPrimeB p) := by
  unfold primesL
  have hsplit : NP = x + 1 + (NP - (x + 1)) := by omega
  rw [List.filter_filter, hsplit, List.range_add, List.filter_append]
  have suffix : (((List.range (NP - (x + 1))).map ((x + 1) + ·)).filter
      (fun p => decide (p ≤ x) && isPrimeB p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp [show ¬ x + 1 + i ≤ x by omega]
  rw [suffix, List.append_nil]

def lamFrom (ps : List Nat) (n : Nat) : Rat :=
  match ps.find? (fun p => n % p == 0) with
  | some p => if isPowOf p n n then logLo p MP else 0
  | none => 0

theorem lam_from (n : Nat) : lamLo n = lamFrom primesL n := by
  unfold lamLo tab lamFrom
  rw [List.find?_map]
  generalize primesL = ps
  change (match (ps.find? (fun p => n % p == 0)).map mkPE with
    | some e => if isPowOf e.p n n then e.lo else 0
    | none => 0) = _
  cases ps.find? (fun p => n % p == 0) <;> rfl

theorem lam_cut (x n : Nat) (hn : n ≤ x) :
    lamLo n = lamFrom (primesL.filter (fun p => decide (p ≤ x))) n := by
  rw [lam_from]
  by_cases hz : n = 0
  · subst n
    have hz0 (ps : List Nat) : lamFrom ps 0 = 0 := by
      unfold lamFrom
      cases ps.find? (fun p => 0 % p == 0) <;> rfl
    rw [hz0, hz0]
  · unfold lamFrom
    rw [List.find?_filter]
    have hp : (fun p : Nat => decide ((decide (p ≤ x)) = true ∧ (n % p == 0) = true)) =
        (fun p => n % p == 0) := by
      funext p
      by_cases h : p ≤ x
      · by_cases he : n % p = 0 <;> simp [h, he]
      · simp [h, Nat.mod_eq_of_lt (show n < p by omega), hz]
    rw [hp]

def cesFrom (ps : List Nat) (x : Nat) : Rat :=
  ((List.range (x + 1)).map fun n => lamFrom ps n * (1 / (n : Rat) * (1 - (n : Rat) / (x : Rat)))).sum

theorem ces_cut (x : Nat) : cesLo x = cesFrom (primesL.filter (fun p => decide (p ≤ x))) x := by
  unfold cesLo cesFrom
  apply congrArg List.sum
  apply List.map_congr_left
  intro n hn
  rw [lam_cut x n (Nat.le_of_lt_succ (List.mem_range.mp hn))]

end W03Analytic

namespace W03Analytic
open LLS.Check

theorem allQ_weaken {f g : Nat → Bool} (h : ∀ q, f q = true → g q = true) :
    ∀ n a, allQ f a n = true → allQ g a n = true := by
  intro n
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a hf
    simp only [allQ, Bool.and_eq_true] at hf ⊢
    exact ⟨h a hf.1, ih _ hf.2⟩

/-- Accept a block using exclusively the divisor budgets, even where fallback generation is possible. -/
theorem via_divisors (a b : Nat) (d : BD) (bn : Nat) (ws : List (Nat × Nat))
    (hd : mkBD 1024 a b = d) (hLa : 0 ≤ d.La)
    (hxLa : (d.x : Rat) ≤ 2 * d.La * d.La) (h64 : ¬ d.x < 64)
    (hs : sideOK d = true) (hnp : d.x < NP) (hw : wListOK d = true)
    (hbn : (Bq d * (SC : Rat)).floor.toNat = bn)
    (hfloor : (bn : Rat) / (SC : Rat) ≤ Bq d)
    (hws : wList d = ws)
    (hall : allQ (fun q => decide (sumDiv q ws 0 < bn)) a (b - a) = true) :
    blockOK 1024 a b = true := by
  unfold blockOK
  rw [hd]
  simp only [h64, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hLa, hxLa⟩, hs, Or.inr ?_⟩
  rw [hbn]
  refine ⟨⟨hnp, hw⟩, ?_⟩
  refine ⟨hfloor, ?_⟩
  rw [hws]
  exact allQ_weaken (f := fun q => decide (sumDiv q ws 0 < bn)) (fun q h => by simp [h]) _ _ hall

end W03Analytic
