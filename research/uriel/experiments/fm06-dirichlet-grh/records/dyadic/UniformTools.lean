import BoundedTable

namespace W03Uniform
open LLS.Check W03Analytic

theorem small_primes :
    primesL.filter (· < P0) = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] := by
  change primesL.filter (fun p => decide (p ≤ 52)) = _
  rw [primes_bounded 52 (by decide)]
  decide +kernel

theorem via_uniform {m a b} {d : BD} (hd : mkBD m a b = d)
    (ha : 0 ≤ d.La) (hx : (d.x : Rat) ≤ 2 * d.La * d.La)
    (h64 : ¬ d.x < 64) (hs : sideOK d = true) (hu : unifOK d = true) :
    blockOK m a b = true := by
  unfold blockOK
  rw [hd]
  simp only [h64, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨ha,hx⟩,hs,Or.inl hu⟩

end W03Uniform

namespace W03Uniform
open LLS.Check W03Analytic

def logEntries (ps : List Nat) : List (Nat × Rat) := ps.map fun p => (p, logLo p MP)

def lamCached (es : List (Nat × Rat)) (n : Nat) : Rat :=
  match es.find? (fun e => n % e.1 == 0) with
  | some e => if isPowOf e.1 n n then e.2 else 0
  | none => 0

theorem lam_cached (ps : List Nat) (n : Nat) : lamFrom ps n = lamCached (logEntries ps) n := by
  unfold lamFrom lamCached logEntries
  rw [List.find?_map]
  change _ = (match (ps.find? (fun p => n % p == 0)).map (fun p => (p, logLo p MP)) with
    | some e => if isPowOf e.1 n n then e.2 else 0
    | none => 0)
  cases ps.find? (fun p => n % p == 0) <;> rfl

def terms (x : Nat) (es : List (Nat × Rat)) (start count : Nat) : Rat :=
  ((List.range' start count).map fun n => lamCached es n * (1 / (n : Rat) * (1 - (n : Rat) / (x : Rat)))).sum

theorem ces_terms (x : Nat) : cesLo x =
    terms x (logEntries (primesL.filter (· ≤ x))) 0 (x+1) := by
  rw [ces_cut]
  unfold cesFrom terms
  rw [List.range_eq_range']
  apply congrArg List.sum
  apply List.map_congr_left
  intro n _
  rw [lam_cached]

theorem terms_split (x : Nat) (es : List (Nat × Rat)) (i n k : Nat) :
    terms x es i (n+k) = terms x es i n + terms x es (i+n) k := by
  unfold terms
  rw [← List.range'_append_1, List.map_append, List.sum_append]

end W03Uniform
