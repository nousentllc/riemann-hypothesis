import QuadraticSemantics

namespace FM06.QuadraticFast
open FM06.Wheel FM06.SignedEnumerator FM06.QuadraticSemantics

/-- Stop at the square root. No library factorization or classical decision
    is part of the executable path. -/
def squareTrial (a : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | fuel+1,d =>
    if a<d*d then true
    else if d*d ∣ a then false
    else squareTrial a fuel (d+1)

theorem squareTrialSpec (a fuel d : ℕ) :
    squareTrial a fuel d=true ↔
      ∀ k, d≤k → k<d+fuel → k*k≤a → ¬ k*k ∣ a := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k hk1 hk2
      omega
    · intro _
      rfl
  | succ fuel ih =>
    rw [squareTrial]
    by_cases hstop : a<d*d
    · rw [if_pos hstop]
      constructor
      · intro _ k hk _ hsq
        have hh := Nat.mul_le_mul hk hk
        omega
      · intro _
        rfl
    · rw [if_neg hstop]
      by_cases hd : d*d ∣ a
      · rw [if_pos hd]
        constructor
        · simp
        · intro h
          exact False.elim (h d (by omega) (by omega) (by omega) hd)
      · rw [if_neg hd,ih]
        constructor
        · intro h k hk1 hk2 hsq
          by_cases he : k=d
          · simpa [he] using hd
          · exact h k (by omega) (by omega) hsq
        · intro h k hk1 hk2 hsq
          exact h k (by omega) (by omega) hsq

def fastSquarefree (a : ℕ) : Bool :=
  if a=0 then true else squareTrial a a 2

theorem fastSquarefreeEq (a : ℕ) : fastSquarefree a = squarefreeBit a := by
  by_cases ha : a=0
  · subst a; decide
  · have hp : 0<a := Nat.pos_of_ne_zero ha
    have ht : fastSquarefree a=true ↔ squarefreeBit a=true := by
      rw [fastSquarefree,if_neg ha,squareTrialSpec,squarefreeBitSpec hp]
      constructor
      · intro h
        apply Nat.squarefree_iff_prime_squarefree.mpr
        intro q hq hd
        have hqd : q ∣ a := dvd_trans (dvd_mul_right q q) hd
        have hle := Nat.le_of_dvd hp hqd
        have hsq := Nat.le_of_dvd hp hd
        exact h q hq.two_le (by omega) hsq hd
      · intro h k hk _ _ hd
        have hu := h k hd
        have he : k=1 := Nat.isUnit_iff.mp hu
        omega
    cases h₁ : fastSquarefree a <;> cases h₂ : squarefreeBit a <;> simp_all

def fastFundamental (s : Bool) (a : ℕ) : Bool :=
  decide (3 ≤ a) &&
  (if a % 2 = 1 then
    fastSquarefree a && (signedResidue s a 4 == 1)
  else if a % 4 = 0 then
    fastSquarefree (a/4) &&
      ((signedResidue s (a/4) 4 == 2) || (signedResidue s (a/4) 4 == 3))
  else false)

theorem fastFundamentalEq (s : Bool) (a : ℕ) :
    fastFundamental s a = fundamentalBit s a := by
  simp [fastFundamental,fundamentalBit,fastSquarefreeEq]

structure SignTable where
  p : ℕ
  positive : ℕ
  negative : ℕ
deriving DecidableEq

def tableBit (t : SignTable) (s : Bool) (a : ℕ) : Bool :=
  (if s then t.negative else t.positive).testBit (a % signPeriod t.p)

def tableCheck (t : SignTable) : Bool :=
  decide (0 < t.p) &&
  [false,true].all (fun s => (List.range (signPeriod t.p)).all
    (fun a => tableBit t s a == negativeBit s a t.p))

theorem tablePositive {t : SignTable} (h : tableCheck t = true) : 0 < t.p :=
  by
    have h' := h
    simp only [tableCheck,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact h'.1

theorem tableBitEq {t : SignTable} (h : tableCheck t = true) (s : Bool) (a : ℕ) :
    tableBit t s a = negativeBit s a t.p := by
  have hp := tablePositive h
  have hper : 0 < signPeriod t.p := by unfold signPeriod; split <;> omega
  have hs : s ∈ [false,true] := by cases s <;> simp
  have h' := h
  simp only [tableCheck,Bool.and_eq_true] at h'
  have ht := List.all_eq_true.mp h'.2 s hs
  have hr := List.all_eq_true.mp ht (a % signPeriod t.p)
    (List.mem_range.mpr (Nat.mod_lt _ hper))
  have he := beq_iff_eq.mp hr
  unfold tableBit at he ⊢
  rw [Nat.mod_mod] at he
  exact he.trans (negativeBitPeriod s a (signPeriod t.p) t.p (dvd_refl _))

def tableSupp (s : Bool) (a : ℕ) : List SignTable → ℕ
  | [] => 1
  | t::ts => (if tableBit t s a then t.p else 1) * tableSupp s a ts

theorem tableSuppEq (s : Bool) (a : ℕ) (ts : List SignTable)
    (hv : ∀ t ∈ ts, tableCheck t = true) :
    tableSupp s a ts = suppression s a (ts.map SignTable.p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := hv t (by simp)
    have hs : ∀ q ∈ ts, tableCheck q=true := fun q h => hv q (by simp [h])
    simp [tableSupp,suppression,tableBitEq ht,ih hs]

theorem mappedPositive (ts : List SignTable)
    (hv : ∀ t ∈ ts, tableCheck t=true) :
    ∀ q ∈ ts.map SignTable.p, 0<q := by
  intro q hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  exact tablePositive (hv t ht)

/-- Cost and interval test short-circuit before any squarefree evaluation. -/
def withinBand (s : Bool) (a A B : ℕ) : List SignTable → ℕ → Bool
  | [], c => decide (c ≤ B ∧ A ≤ (B/c)*c)
  | t::ts, c => if B<c then false else
      withinBand s a A B ts (c * (if tableBit t s a then t.p else 1))

theorem withinBandSpec (s : Bool) (a A B : ℕ) (ts : List SignTable) (c : ℕ)
    (hv : ∀ t ∈ ts, tableCheck t=true) :
    withinBand s a A B ts c=true ↔
      c * suppression s a (ts.map SignTable.p) ≤ B ∧
      A ≤ (B/(c * suppression s a (ts.map SignTable.p))) *
        (c * suppression s a (ts.map SignTable.p)) := by
  induction ts generalizing c with
  | nil => simp [withinBand,suppression]
  | cons t ts ih =>
    have ht := hv t (by simp)
    have hs : ∀ q ∈ ts, tableCheck q=true := fun q h => hv q (by simp [h])
    by_cases hc : B<c
    · have hp := suppressionPositive s a ((t::ts).map SignTable.p)
        (mappedPositive (t::ts) hv)
      have hle : c ≤ c * suppression s a ((t::ts).map SignTable.p) := by
        simpa using Nat.mul_le_mul_left c (Nat.succ_le_of_lt hp)
      have hn : ¬ c * suppression s a ((t::ts).map SignTable.p) ≤ B := by omega
      simp only [withinBand,if_pos hc,hn,false_and,Bool.false_eq_true]
    · simp only [withinBand,if_neg hc]
      rw [ih _ hs, tableBitEq ht]
      simp only [List.map_cons,suppression,Nat.mul_assoc]

def residuePass (W A B : ℕ) (ps ts : List SignTable) (s : Bool) (r : ℕ) : Bool :=
  let K := tableSupp s r ps
  (wheelCandidates W r B K).all (fun a =>
    !(withinBand s a A B ts (a*K) && fastFundamental s a))

def shardPass (W A B : ℕ) (ps ts : List SignTable) (lo hi : ℕ) : Bool :=
  [false,true].all (fun s => (List.range (hi-lo)).all
    (fun j => residuePass W A B ps ts s (lo+j)))

theorem shardSound {W A B lo hi r : ℕ} {ps ts : List SignTable}
    (h : shardPass W A B ps ts lo hi=true) (hlo : lo≤r) (hhi : r<hi)
    (s : Bool) : residuePass W A B ps ts s r=true := by
  have hs : s ∈ [false,true] := by cases s <;> simp
  have h1 := List.all_eq_true.mp h s hs
  have h2 := List.all_eq_true.mp h1 (r-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hlo] using h2

/-- Exact complete coverage, independent of producer counts or survivor hashes. -/
theorem coveredShardsEmpty {W A B : ℕ} (ps ts : List SignTable)
    (hW : 0<W)
    (hp : ∀ t∈ps, tableCheck t=true) (ht : ∀ t∈ts, tableCheck t=true)
    (hper : ∀ q∈ps.map SignTable.p, signPeriod q ∣ W)
    (hcover : ∀ r<W, ∃ lo hi, lo≤r ∧ r<hi ∧ shardPass W A B ps ts lo hi=true) :
    acceptedCandidates W A B (ps.map SignTable.p) (ts.map SignTable.p) fundamentalBit=[] := by
  cases he : acceptedCandidates W A B (ps.map SignTable.p) (ts.map SignTable.p) fundamentalBit with
  | nil => rfl
  | cons z zs =>
    exfalso
    have hz : z ∈ acceptedCandidates W A B (ps.map SignTable.p)
        (ts.map SignTable.p) fundamentalBit := by rw [he]; simp
    obtain ⟨s,a⟩ := z
    obtain ⟨hf,ha,hcost,hband⟩ := acceptedCandidatesSound hz
    have hK := suppressionPositive s a (ps.map SignTable.p) (mappedPositive ps hp)
    have hT := suppressionPositive s a (ts.map SignTable.p) (mappedPositive ts ht)
    have hS : 0 < suppression s a (ps.map SignTable.p ++ ts.map SignTable.p) := by
      rw [suppressionAppend]; exact Nat.mul_pos hK hT
    have hd : suppression s a (ps.map SignTable.p) ∣
        suppression s a (ps.map SignTable.p ++ ts.map SignTable.p) := by
      rw [suppressionAppend]; exact dvd_mul_right _ _
    have hm := wheelCandidateComplete ha hW hK hS hd hcost
    have hperiod : tableSupp s (a%W) ps = suppression s a (ps.map SignTable.p) :=
      (tableSuppEq s (a%W) ps hp).trans (suppressionPeriod s a W _ hper)
    have hm' : a ∈ wheelCandidates W (a%W) B (tableSupp s (a%W) ps) := by
      rw [hperiod]; exact hm
    obtain ⟨lo,hi,hlo,hhi,hpass⟩ := hcover (a%W) (Nat.mod_lt _ hW)
    have hr := shardSound hpass hlo hhi s
    unfold residuePass at hr
    have hreject := List.all_eq_true.mp hr a hm'
    have hwithin : withinBand s a A B ts (a*tableSupp s (a%W) ps)=true := by
      apply (withinBandSpec s a A B ts _ ht).mpr
      rw [hperiod,Nat.mul_assoc,← suppressionAppend]
      exact ⟨hcost,hband⟩
    have hfund : fastFundamental s a=true := by rw [fastFundamentalEq]; exact hf
    simp [hwithin,hfund] at hreject

#print axioms squareTrial
#print axioms squareTrialSpec
#print axioms fastSquarefree
#print axioms fastSquarefreeEq
#print axioms fastFundamental
#print axioms fastFundamentalEq
#print axioms SignTable
#print axioms tableBit
#print axioms tableCheck
#print axioms tablePositive
#print axioms tableBitEq
#print axioms tableSupp
#print axioms tableSuppEq
#print axioms mappedPositive
#print axioms withinBand
#print axioms withinBandSpec
#print axioms residuePass
#print axioms shardPass
#print axioms shardSound
#print axioms coveredShardsEmpty
end FM06.QuadraticFast
