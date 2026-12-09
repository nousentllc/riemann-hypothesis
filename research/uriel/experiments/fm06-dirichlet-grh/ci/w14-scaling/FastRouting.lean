import FastArithmetic

/-! W14D.3: table-driven list routing. The checker computes with supplied
factorizations and validates every consulted table. Classical finite sets
appear only in the equivalence proofs. -/
namespace FM06.Fast
open FM06.Raw FM06.Scaling FM06.Interpretation FM06.Obstruction FM06.Certificate

def squareKeys (m : ℕ) (f : Factors) : List ℕ :=
  f.keys.filter (fun p => decide (p^2 ∣ m))

def largeKeys (m y : ℕ) (f : Factors) : List ℕ :=
  f.keys.filter (fun p => decide (y < p ∧ ¬ p^2 ∣ m))

def listGcd : List ℕ → ℕ
  | [] => 0
  | p::ps => Nat.gcd (p-1) (listGcd ps)

theorem gcdKeysSpec (ks : List ℕ) (l : ℕ) :
    l ∣ listGcd ks ↔ ∀ p ∈ ks, l ∣ p-1 := by
  induction ks with
  | nil => simp [listGcd]
  | cons p ps ih => simp [listGcd,Nat.dvd_gcd_iff,ih]

def gcdFast (m y : ℕ) (f : Factors) : ℕ := listGcd (largeKeys m y f)

def shapeFast (m : ℕ) (f : Factors) : Bool :=
  decide (¬ 4 ∣ m) &&
    (f.keys.all (fun p => decide (¬ p^3 ∣ m)) &&
      decide ((squareKeys m f).length ≤ 1))

def dedupKeys : List ℕ → List ℕ
  | [] => []
  | p::ps => if ps.contains p then dedupKeys ps else p::dedupKeys ps

theorem memDedupKeys (p : ℕ) (ks : List ℕ) :
    p ∈ dedupKeys ks ↔ p ∈ ks := by
  induction ks with
  | nil => simp [dedupKeys]
  | cons q qs ih =>
    by_cases h : q ∈ qs
    · have he : qs.contains q = true := by simpa using h
      simp only [dedupKeys,he,if_true,ih,List.mem_cons]
      exact ⟨Or.inr,fun h' => h'.elim (fun e => by simpa [e] using h) id⟩
    · have he : qs.contains q = false := by simpa using h
      simp [dedupKeys,h,he,ih]

/-- Only factors that affect the chosen routing branch need validation.
The table is keyed by the integer being factored. -/
def tableCheck (m y : ℕ) (f : Factors) (table : ℕ → Factors) : Bool :=
  if squareKeys m f = [] then
    if gcdFast m y f = 0 then
      f.keys.all (fun p => factorFast (p-1) (table (p-1)))
    else factorFast (gcdFast m y f) (table (gcdFast m y f))
  else true

def orderKeys (m y : ℕ) (f : Factors) (table : ℕ → Factors) : List ℕ :=
  let sq := squareKeys m f
  let g := gcdFast m y f
  if sq = [] then
    if g = 0 then
      dedupKeys ((f.keys.flatMap (fun p => (table (p-1)).keys)).filter
        (fun l => decide (3 ≤ l)))
    else (table g).keys.filter (fun l => decide (3 ≤ l))
  else sq.filter (fun l => decide (3 ≤ l ∧ (g = 0 ∨ l ∣ g)))

theorem factorKeys {m : ℕ} {f : Factors} (h : factorFast m f = true) :
    f.keys.toFinset = m.primeFactors := by
  rw [factorFastEq] at h
  have hs := interpretSupport f (fun p hp => (((rawFactorSpec m f).mp h).2.1 p hp).2)
  rw [rawFactorSound h,Nat.support_factorization] at hs
  exact hs.symm

theorem squareKeysSet {m : ℕ} {f : Factors} (h : factorFast m f = true) :
    (squareKeys m f).toFinset = squarePrimes m := by
  ext p
  simp only [List.mem_toFinset,squareKeys,List.mem_filter,decide_eq_true_eq,
    squarePrimes,Finset.mem_filter]
  rw [← factorKeys h,List.mem_toFinset]

theorem largeKeysSet {m y : ℕ} {f : Factors} (h : factorFast m f = true) :
    (largeKeys m y f).toFinset = largeSimplePrimes m y := by
  ext p
  simp only [List.mem_toFinset,largeKeys,List.mem_filter,decide_eq_true_eq,
    largeSimplePrimes,Finset.mem_filter]
  rw [← factorKeys h,List.mem_toFinset]

theorem gcdFastCorrect {m y : ℕ} {f : Factors} (h : factorFast m f = true) :
    gcdFast m y f = largeSimpleGcd m y := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro p hp
    rw [← largeKeysSet (y:=y) h,List.mem_toFinset] at hp
    exact (gcdKeysSpec _ _).mp (dvd_refl _) p hp
  · apply (gcdKeysSpec _ _).mpr
    intro p hp
    have hm : p ∈ largeSimplePrimes m y := by
      rw [← largeKeysSet (y:=y) h,List.mem_toFinset]
      exact hp
    exact Finset.dvd_gcd_iff.mp (dvd_refl (largeSimpleGcd m y)) p hm

theorem shapeFastSpec {m : ℕ} {f : Factors} (h : factorFast m f = true) :
    shapeFast m f = true ↔ shapeFilter m := by
  have hn := ((rawFactorSpec m f).mp ((factorFastEq m f) ▸ h)).1
  have hc := List.toFinset_card_of_nodup (hn.filter (fun p => decide (p^2 ∣ m)))
  change (squareKeys m f).toFinset.card = (squareKeys m f).length at hc
  rw [squareKeysSet h] at hc
  simp only [shapeFast,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,shapeFilter,← hc]
  constructor
  · rintro ⟨ha,hb,hd⟩
    exact ⟨ha,fun p hp => hb p (List.mem_toFinset.mp (by rw [factorKeys h]; exact hp)),hd⟩
  · rintro ⟨ha,hb,hd⟩
    exact ⟨ha,fun p hp => hb p (by rw [← factorKeys h]; exact List.mem_toFinset.mpr hp),hd⟩

/-- Exact membership equality with the already verified W14D.1 route.
The proof does not rely on an asserted order list or a producer count. -/
theorem orderKeysCorrect {m y : ℕ} {f : Factors} {table : ℕ → Factors}
    (hf : factorFast m f = true) (ht : tableCheck m y f table = true) :
    (orderKeys m y f table).toFinset = oddOrderCandidates m y := by
  have hg := gcdFastCorrect (y:=y) hf
  have hs := squareKeysSet hf
  have hzero : squareKeys m f = [] ↔ ¬ (squarePrimes m).Nonempty := by
    rw [← hs,Finset.nonempty_iff_ne_empty,not_not,List.toFinset_eq_empty_iff]
  unfold orderKeys oddOrderCandidates
  dsimp only
  by_cases hsq : squareKeys m f = []
  · have hns := hzero.mp hsq
    simp only [if_pos hsq,if_neg hns,← hg]
    by_cases hz : gcdFast m y f = 0
    · simp only [if_pos hz]
      have hpm : ∀ p ∈ f.keys, factorFast (p-1) (table (p-1)) = true := by
        have hh : f.keys.all (fun p => factorFast (p-1) (table (p-1))) = true := by
          simpa only [tableCheck,if_pos hsq,if_pos hz] using ht
        exact List.all_eq_true.mp hh
      ext l
      simp only [List.mem_toFinset,memDedupKeys,List.mem_filter,decide_eq_true_eq,
        List.mem_flatMap,Finset.mem_filter,Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨p,hp,hl⟩,hl3⟩
        exact ⟨⟨p,by rw [← factorKeys hf]; exact List.mem_toFinset.mpr hp,
          by rw [← factorKeys (hpm p hp)]; exact List.mem_toFinset.mpr hl⟩,hl3⟩
      · rintro ⟨⟨p,hp,hl⟩,hl3⟩
        have hk : p ∈ f.keys := List.mem_toFinset.mp (by rw [factorKeys hf]; exact hp)
        exact ⟨⟨p,hk,List.mem_toFinset.mp (by rw [factorKeys (hpm p hk)]; exact hl)⟩,hl3⟩
    · simp only [if_neg hz]
      have hgf : factorFast (gcdFast m y f) (table (gcdFast m y f)) = true := by
        simpa only [tableCheck,if_pos hsq,if_neg hz] using ht
      rw [List.toFinset_filter,factorKeys hgf]
      ext l
      simp
  · have hns : (squarePrimes m).Nonempty := by
      by_contra hn
      exact hsq (hzero.mpr hn)
    simp only [if_neg hsq,if_pos hns,← hg,List.toFinset_filter,hs]
    ext l
    simp

/-- Check a contiguous block. The offset loop is proportional to the
    block width, not its upper endpoint. Every modulus factorization is
    validated, including pruned shapes and empty order lists. -/
def blockFast (lo hi y : ℕ) (fs table : ℕ → Factors)
    (cs : ℕ → ℕ → RankData) : Bool :=
  (List.range (hi+1-lo)).all (fun i =>
    let m := lo+i
    if m < 3 then true else
      factorFast m (fs m) &&
      (if shapeFast m (fs m) then
        tableCheck m y (fs m) table &&
        (orderKeys m y (fs m) table).all (fun l => fullFast m l y (fs m) (cs m l))
       else true))

theorem blockFastSound {lo hi y : ℕ} {fs table : ℕ → Factors}
    {cs : ℕ → ℕ → RankData} (h : blockFast lo hi y fs table cs = true)
    {m l : ℕ} (hm : 3 ≤ m) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (hc : OddMinimalCandidate m y l) :
    ¬ ∃ ψ : DirichletCharacter ℂ m, orderOf ψ = l ∧
        ∀ u ∈ smallPrimeUnits m y, ψ u = 1 := by
  unfold blockFast at h
  have hi : m-lo ∈ List.range (hi+1-lo) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (m-lo) hi
  have he : lo+(m-lo) = m := by omega
  simp only [he,if_neg (not_lt.mpr hm),Bool.and_eq_true] at hh
  have hf := hh.1
  have hs := (shapeFastSpec hf).mpr (oddCandidatePassesShape hc)
  have ht : tableCheck m y (fs m) table = true ∧
      (orderKeys m y (fs m) table).all (fun l => fullFast m l y (fs m) (cs m l)) = true := by
    simpa only [hs,if_true,Bool.and_eq_true] using hh.2
  have hl : l ∈ orderKeys m y (fs m) table := by
    apply List.mem_toFinset.mp
    rw [orderKeysCorrect hf ht.1]
    exact oddCandidateOrderListed (by omega) hc
  exact fullFastSound _ _ (List.all_eq_true.mp ht.2 l hl)

/-- Exact block coverage is a theorem premise, not an inferred count.
    A list of checked intervals need only cover each modulus from 3 to B.
    No global factor table or rank supply is assumed correct. -/
theorem boundedGenerationFromFastBlocks (B n y : ℕ) [NeZero n] (hn : n ≤ B)
    (blocks : List (ℕ × ℕ))
    (fs table : ℕ → Factors) (cs : ℕ → ℕ → RankData)
    (hcover : ∀ m, 3 ≤ m → m ≤ B → ∃ b ∈ blocks, b.1 ≤ m ∧ m ≤ b.2)
    (hblocks : ∀ b ∈ blocks, blockFast b.1 b.2 y fs table cs = true)
    (hquad : ∀ f (χ : DirichletCharacter ℂ f), f ≠ 0 → χ.IsPrimitive →
      orderOf χ = 2 → ¬ obstructionCost f y χ ∣ n) :
    ¬ generationFails n y := by
  apply boundedGenerationFromRankChecks B n y hn hquad
  intro m l hm hB hc
  obtain ⟨b,hb,hlo,hhi⟩ := hcover m hm hB
  exact blockFastSound (hblocks b hb) hm hlo hhi hc

#print axioms squareKeys
#print axioms largeKeys
#print axioms listGcd
#print axioms gcdKeysSpec
#print axioms gcdFast
#print axioms shapeFast
#print axioms dedupKeys
#print axioms memDedupKeys
#print axioms tableCheck
#print axioms orderKeys
#print axioms factorKeys
#print axioms squareKeysSet
#print axioms largeKeysSet
#print axioms gcdFastCorrect
#print axioms shapeFastSpec
#print axioms orderKeysCorrect
#print axioms blockFast
#print axioms blockFastSound
#print axioms boundedGenerationFromFastBlocks
end FM06.Fast
