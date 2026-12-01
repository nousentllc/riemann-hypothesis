import Chunk0.Prefix

/-!
# Chunk 0 rows with cutoff `x ≥ 64`: a kernel-cheap reformulation of the per-modulus branch

For `x < 300` the pinned tables `primesL` / `tab` / `smallPrimes` (all built from the primes below
`2000` by trial division) can be replaced by their prefix `PB` below `300` without changing any
value that `blockOK` reads. `blockOK_of_blockS` proves that the short-table boolean `blockS` implies
the pinned `blockOK`; the `checkGen` fallback is discharged by the bitmask sweep of `Chunk0.Mask`.
The uniform branch `unifOK` is never evaluated: `blockOK` accepts through its right disjunct.
-/

namespace FM06.Chunk0
open LLS.Check Ankeny.Checker W03Uniform

/-- The primes below `300`. -/
def PB : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def restP : List Nat := ((List.range 1700).map (300 + ·)).filter isPrimeB

theorem primesL_split : primesL = PB ++ restP := by
  unfold primesL NP restP
  rw [show (2000 : Nat) = 300 + 1700 from rfl, List.range_add, List.filter_append]
  have h : (List.range 300).filter isPrimeB = PB := by decide +kernel
  rw [h]

theorem smallPrimes_eq : smallPrimes = primesL := by
  unfold smallPrimes primesL NP isPrimeB; rfl

theorem restP_ge {g : Nat} (h : g ∈ restP) : 300 ≤ g := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  omega

theorem primesL_filter_le {x : Nat} (hx : x < 300) : primesL.filter (· ≤ x) = PB.filter (· ≤ x) := by
  rw [primesL_split, List.filter_append]
  have : restP.filter (· ≤ x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    have := restP_ge hg
    simp; omega
  rw [this, List.append_nil]

/-- Candidate generators `g ≤ y < 300`. -/
def candsB (q y : Nat) : List Nat := PB.filter fun g => g ≤ y && g < q && Nat.gcd g q == 1

theorem gensFor_lt300 {q y : Nat} (k : Nat) (hy : y < 300) : gensFor q y k = (candsB q y).take k := by
  unfold gensFor
  rw [smallPrimes_eq, primesL_split, List.filter_append]
  have tail : restP.filter (fun g => g ≤ y && g < q && Nat.gcd g q == 1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    have := restP_ge hg
    simp [show ¬ g ≤ y by omega]
  rw [tail, List.append_nil]
  rfl

/-! ### The Cesàro sum with the short table -/

def tabS : List PE := PB.map mkPE

def lamLoS (n : Nat) : Rat :=
  match tabS.find? (fun e => n % e.p == 0) with
  | some e => if isPowOf e.p n n then e.lo else 0
  | none => 0

theorem tab_find {n : Nat} (hn : n < 300) :
    tab.find? (fun e => n % e.p == 0) = tabS.find? (fun e => n % e.p == 0) := by
  unfold tab tabS
  rw [primesL_split, List.map_append, List.find?_append]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : (PB.map mkPE).find? (fun e => 0 % e.p == 0) = some (mkPE 2) := by
      unfold PB; simp [List.find?_cons]
    rw [this]; rfl
  · have : (restP.map mkPE).find? (fun e => n % e.p == 0) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have := restP_ge hp
      simp [mkPE, Nat.mod_eq_of_lt (show n < p by omega)]
      omega
    rw [this, Option.or_none]

theorem lamLo_eq {n : Nat} (hn : n < 300) : lamLo n = lamLoS n := by
  unfold lamLo lamLoS; rw [tab_find hn]; rfl

def cesLoS (x : Nat) : Rat :=
  ((List.range (x + 1)).map fun n => lamLoS n * (1 / (n : Rat) * (1 - (n : Rat) / (x : Rat)))).sum

theorem cesLo_eq {x : Nat} (hx : x < 300) : cesLo x = cesLoS x := by
  unfold cesLo cesLoS
  rw [List.map_congr_left (fun n hn => by rw [lamLo_eq (by have := List.mem_range.mp hn; omega)])]

/-- `mkBD` with the short Cesàro table. -/
def mkBDS (m a b : Nat) : BD :=
  let La := logLo a m
  let x := (2 * La * La).floor.toNat
  let r := Nat.sqrt (x * 4 ^ 20)
  let l1 := logLo x MP
  { x, s1 := (r : Rat) / (2 ^ 20 : Nat), s2 := ((r + 1 : Nat) : Rat) / (2 ^ 20 : Nat), l1,
    l2 := logHi x MP, La, Lb := logHi b m, Pc := if x < NP then cesLoS x else l1 - 2 }

theorem mkBDS_x (m a b : Nat) : (mkBDS m a b).x = (mkBD m a b).x := rfl

theorem mkBD_eq {m a b : Nat} (hx : (mkBD m a b).x < 300) : mkBD m a b = mkBDS m a b := by
  have hx' : ((2 * logLo a m * logLo a m).floor.toNat) < 300 := hx
  simp only [mkBD, mkBDS, cesLo_eq hx']

/-! ### The per-prime cost list with the short table -/

def wListS (d : BD) : List (Nat × Nat) := (PB.filter (· ≤ d.x)).map fun p => (p, Wn d p)

def wListOKS (d : BD) : Bool :=
  (PB.filter (· ≤ d.x)).all fun p =>
    peOK d (mkPE p) && decide (wOf d (mkPE p) ≤ (Wn d p : Rat) / (SC : Rat))

theorem wList_eq {d : BD} (hx : d.x < 300) : wList d = wListS d := by
  unfold wList wListS; rw [primesL_filter_le hx]

theorem wListOK_eq {d : BD} (hx : d.x < 300) : wListOK d = wListOKS d := by
  unfold wListOK wListOKS; rw [primesL_filter_le hx]

/-! ### One block in the per-modulus branch -/

theorem allQ_of {f g : Nat → Bool} (h : ∀ q, g q = true → f q = true) :
    ∀ a n, allQ g a n = true → allQ f a n = true
  | _, 0, _ => rfl
  | a, n + 1, hg => by
    simp only [allQ, Bool.and_eq_true] at hg ⊢
    exact ⟨h a hg.1, allQ_of h (a + 1) n hg.2⟩

/-- Number of bitmask sweeps used for the `checkGen` fallback. -/
def NSW : Nat := 1

def fallbackOK (q x : Nat) : Bool := decide (1 < q) && maskOK q ((candsB q x).take q) NSW

theorem checkGen_of_fallback {q x : Nat} (hx : x < 300) (h : fallbackOK q x = true) :
    checkGen q x = true := by
  simp only [fallbackOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : reachesAll q (gensFor q x q) = true := by
    rw [gensFor_lt300 q hx]; exact reachesAll_of_maskOK h.1 _ NSW h.2
  simp [checkGen, hr]

def blockS (a b : Nat) : Bool :=
  let d := mkBDS 1024 a b
  let Bn := (Bq d * (SC : Rat)).floor.toNat
  decide (d.x < 300) && decide (64 ≤ d.x) && sideOK d && wListOKS d &&
    decide ((Bn : Rat) / (SC : Rat) ≤ Bq d) &&
    allQ (fun q => decide (sumDiv q (wListS d) 0 < Bn) || fallbackOK q d.x) a (b - a)

theorem blockOK_of_blockS {a b : Nat} (h : blockS a b = true) : blockOK 1024 a b = true := by
  simp only [blockS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h300, h64⟩, hs⟩, hw⟩, hB⟩, hq⟩ := h
  rw [mkBDS_x] at h300 h64
  have e := mkBD_eq h300
  have g1 := decide_eq_true (La_nonneg 1024 a b)
  have g2 := decide_eq_true (x_le 1024 a b)
  rw [e] at g1 g2 h300 h64
  have hN : decide ((mkBDS 1024 a b).x < NP) = true := decide_eq_true (by unfold NP; omega)
  unfold blockOK
  simp only [e, g1, g2, Bool.true_and, ite_cond_eq_false _ _ (eq_false (show ¬ (mkBDS 1024 a b).x < 64 by omega)), hs, hN,
    wListOK_eq h300, hw, wList_eq h300, decide_eq_true hB, Bool.or_eq_true, Bool.and_eq_true]
  refine Or.inr ?_
  refine allQ_of (fun q hq => ?_) a (b - a) hq
  simp only [Bool.or_eq_true] at hq ⊢
  exact hq.imp id (checkGen_of_fallback h300)

theorem allQ_add (f : Nat → Bool) : ∀ (a n m : Nat), allQ f a (n + m) = (allQ f a n && allQ f (a + n) m)
  | a, 0, m => by simp [allQ]
  | a, n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [allQ, allQ_add f (a + 1) n m, Bool.and_assoc, show a + 1 + n = a + (n + 1) by omega]

theorem allQ_spec {f : Nat → Bool} : ∀ (a n : Nat), allQ f a n = true → ∀ q, a ≤ q → q < a + n → f q = true
  | _, 0, _, q, h1, h2 => by omega
  | a, n + 1, h, q, h1, h2 => by
    simp only [allQ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allQ_spec (a + 1) n h.2 q hlt (by omega)

end FM06.Chunk0
