import WheelArithmetic

namespace FM06.SignedEnumerator
open FM06.Wheel

/-- The period at two is eight, not two. -/
def signPeriod (p : ℕ) : ℕ := if p = 2 then 8 else p

/-- Reference sign bit: zero is not negative. For an odd prime the
quadratic nonresidue test uses direct square enumeration, not a producer bit.
The bridge to arbitrary primitive complex characters is a separate obligation. -/
def negativeBit (s : Bool) (a p : ℕ) : Bool :=
  if p = 2 then
    let r := signedResidue s a 8
    (r == 3) || (r == 5)
  else
    let r := signedResidue s a p
    (r != 0) && !((List.range p).any (fun z => z*z % p == r))

theorem negativeBitPeriod (s : Bool) (a W p : ℕ)
    (hd : signPeriod p ∣ W) :
    negativeBit s (a % W) p = negativeBit s a p := by
  by_cases h : p = 2
  · subst p
    have he : 8 ∣ W := by simpa [signPeriod] using hd
    simp only [negativeBit, if_pos rfl]
    rw [signedResiduePeriod s a W 8 he]
  · have he : p ∣ W := by simpa [signPeriod,h] using hd
    simp only [negativeBit, if_neg h]
    rw [signedResiduePeriod s a W p he]

def suppression (s : Bool) (a : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => (if negativeBit s a p then p else 1) * suppression s a ps

theorem suppressionAppend (s : Bool) (a : ℕ) (ps ts : List ℕ) :
    suppression s a (ps ++ ts) = suppression s a ps * suppression s a ts := by
  induction ps with
  | nil => simp [suppression]
  | cons p ps ih => simp [suppression, ih, Nat.mul_assoc]

theorem suppressionPositive (s : Bool) (a : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) : 0 < suppression s a ps := by
  induction ps with
  | nil => simp [suppression]
  | cons p ps ih =>
    have hhead := hp p (by simp)
    have htail : ∀ q ∈ ps, 0 < q := fun q h => hp q (by simp [h])
    simp only [suppression]
    exact Nat.mul_pos (by split <;> omega) (ih htail)

theorem suppressionPeriod (s : Bool) (a W : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, signPeriod p ∣ W) :
    suppression s (a % W) ps = suppression s a ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hhead := hp p (by simp)
    have htail : ∀ q ∈ ps, signPeriod q ∣ W := fun q h => hp q (by simp [h])
    simp only [suppression]
    rw [negativeBitPeriod s a W p hhead, ih htail]

/-- Enumerate both signs and all canonical residues. -/
def signedCandidates (W B : ℕ) (ps : List ℕ) : List (Bool × ℕ) :=
  [false,true].flatMap (fun s =>
    (List.range W).flatMap (fun r =>
      (wheelCandidates W r B (suppression s r ps)).map (fun a => (s,a))))

theorem signedCandidatesComplete {s : Bool} {a W B : ℕ} {ps ts : List ℕ}
    (ha : 0 < a) (hW : 0 < W)
    (hp : ∀ p ∈ ps, 0 < p) (ht : ∀ p ∈ ts, 0 < p)
    (hper : ∀ p ∈ ps, signPeriod p ∣ W)
    (hcost : a * suppression s a (ps ++ ts) ≤ B) :
    (s,a) ∈ signedCandidates W B ps := by
  have hK := suppressionPositive s a ps hp
  have hT := suppressionPositive s a ts ht
  have hS : 0 < suppression s a (ps ++ ts) := by
    rw [suppressionAppend]
    exact Nat.mul_pos hK hT
  have hd : suppression s a ps ∣ suppression s a (ps ++ ts) := by
    rw [suppressionAppend]
    exact dvd_mul_right _ _
  have hm := wheelCandidateComplete ha hW hK hS hd hcost
  have hperiod := suppressionPeriod s a W ps hper
  unfold signedCandidates
  apply List.mem_flatMap.mpr
  refine ⟨s, by cases s <;> simp, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a % W, List.mem_range.mpr (Nat.mod_lt _ hW), ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, by rw [hperiod]; exact hm, rfl⟩

/-- There is a multiple in [A,B] exactly when the greatest multiple
not exceeding B lies above A. No floating point or rounding is used. -/
theorem multipleInBandIff {A B C : ℕ} (hC : 0 < C) :
    (∃ k : ℕ, A ≤ k*C ∧ k*C ≤ B) ↔ A ≤ (B/C)*C := by
  constructor
  · rintro ⟨k,hA,hB⟩
    have hk : k ≤ B/C := (Nat.le_div_iff_mul_le hC).mp hB
    exact hA.trans (Nat.mul_le_mul_right C hk)
  · intro h
    exact ⟨B/C,h,Nat.div_mul_le_self B C⟩

/-- Reference squarefree bit for small arithmetic pilots, not the scalable sieve. -/
def squarefreeBit (a : ℕ) : Bool :=
  (List.range (a+1)).all (fun d =>
    if 2 ≤ d then decide (¬ d*d ∣ a) else true)

def fundamentalBit (s : Bool) (a : ℕ) : Bool :=
  decide (3 ≤ a) &&
  (if a % 2 = 1 then
    squarefreeBit a && (signedResidue s a 4 == 1)
  else if a % 4 = 0 then
    squarefreeBit (a/4) &&
      ((signedResidue s (a/4) 4 == 2) || (signedResidue s (a/4) 4 == 3))
  else false)

def acceptedCandidates (W A B : ℕ) (ps ts : List ℕ)
    (fund : Bool → ℕ → Bool) : List (Bool × ℕ) :=
  (signedCandidates W B ps).filter (fun z =>
    let C := z.2 * suppression z.1 z.2 (ps ++ ts)
    fund z.1 z.2 && decide (0 < z.2 ∧ C ≤ B ∧ A ≤ (B/C)*C))

theorem acceptedCandidatesComplete {s : Bool} {a W A B : ℕ}
    {ps ts : List ℕ} {fund : Bool → ℕ → Bool}
    (ha : 0 < a) (hW : 0 < W)
    (hp : ∀ p ∈ ps, 0 < p) (ht : ∀ p ∈ ts, 0 < p)
    (hper : ∀ p ∈ ps, signPeriod p ∣ W)
    (hf : fund s a = true)
    (hcost : a * suppression s a (ps ++ ts) ≤ B)
    (hband : A ≤ (B/(a * suppression s a (ps ++ ts))) *
      (a * suppression s a (ps ++ ts))) :
    (s,a) ∈ acceptedCandidates W A B ps ts fund := by
  unfold acceptedCandidates
  apply List.mem_filter.mpr
  refine ⟨signedCandidatesComplete ha hW hp ht hper hcost, ?_⟩
  simp [hf,ha,hcost,hband]

theorem acceptedCandidatesSound {s : Bool} {a W A B : ℕ}
    {ps ts : List ℕ} {fund : Bool → ℕ → Bool}
    (h : (s,a) ∈ acceptedCandidates W A B ps ts fund) :
    fund s a = true ∧ 0 < a ∧ a * suppression s a (ps ++ ts) ≤ B ∧
    A ≤ (B/(a * suppression s a (ps ++ ts))) *
      (a * suppression s a (ps ++ ts)) := by
  unfold acceptedCandidates at h
  have h' := (List.mem_filter.mp h).2
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h'

theorem emptyExcludes {s : Bool} {a W A B : ℕ}
    {ps ts : List ℕ} {fund : Bool → ℕ → Bool}
    (ha : 0 < a) (hW : 0 < W)
    (hp : ∀ p ∈ ps, 0 < p) (ht : ∀ p ∈ ts, 0 < p)
    (hper : ∀ p ∈ ps, signPeriod p ∣ W)
    (hf : fund s a = true)
    (hcost : a * suppression s a (ps ++ ts) ≤ B)
    (hband : ∃ k : ℕ, A ≤ k * (a * suppression s a (ps ++ ts)) ∧
      k * (a * suppression s a (ps ++ ts)) ≤ B)
    (he : acceptedCandidates W A B ps ts fund = []) : False := by
  have hC : 0 < a * suppression s a (ps ++ ts) := by
    rw [suppressionAppend]
    exact Nat.mul_pos ha (Nat.mul_pos
      (suppressionPositive s a ps hp) (suppressionPositive s a ts ht))
  have hm := acceptedCandidatesComplete ha hW hp ht hper hf hcost
    ((multipleInBandIff hC).mp hband)
  rw [he] at hm
  simp at hm

theorem oddTwoNegative : negativeBit false 5 2 = true := by decide
theorem zeroTwoNotNegative : negativeBit true 8 2 = false := by decide
theorem oddThreeNegative : negativeBit false 2 3 = true := by decide
theorem primitiveFourSignControl :
    fundamentalBit true 4 = true ∧ fundamentalBit false 4 = false := by decide
theorem primitiveEightSignControl :
    fundamentalBit true 8 = true ∧ fundamentalBit false 8 = true := by decide
theorem finiteEmptyControl : acceptedCandidates 8 3 3 [2] [] fundamentalBit = [] := by decide
theorem finiteNonemptyControl :
    acceptedCandidates 8 4 5 [2] [] fundamentalBit = [(true,4)] := by decide

#print axioms signPeriod
#print axioms negativeBit
#print axioms negativeBitPeriod
#print axioms suppression
#print axioms suppressionAppend
#print axioms suppressionPositive
#print axioms suppressionPeriod
#print axioms signedCandidates
#print axioms signedCandidatesComplete
#print axioms multipleInBandIff
#print axioms squarefreeBit
#print axioms fundamentalBit
#print axioms acceptedCandidates
#print axioms acceptedCandidatesComplete
#print axioms acceptedCandidatesSound
#print axioms emptyExcludes
#print axioms oddTwoNegative
#print axioms zeroTwoNotNegative
#print axioms oddThreeNegative
#print axioms primitiveFourSignControl
#print axioms primitiveEightSignControl
#print axioms finiteEmptyControl
#print axioms finiteNonemptyControl
end FM06.SignedEnumerator
