import RawBridge
import ScalableArithmetic

/-! The arithmetic implementation is a refinement of the accepted raw
checker, not a new mathematical criterion. All equalities are for arbitrary
inputs, including rejected ones. -/
namespace FM06.Fast
open FM06.Raw FM06.Scaling FM06.Interpretation FM06.Obstruction FM06.Certificate

/-- Structurally recursive trial division: stop as soon as d² > p.
No sqrt computation, dependent recursion, or list of length p is used. -/
def trialFast (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, d =>
    if p < d*d then true
    else if d ∣ p then false
    else trialFast p fuel (d+1)

theorem trialFastSpec (p fuel d : ℕ) :
    trialFast p fuel d = true ↔
      ∀ k, d ≤ k → k < d+fuel → k*k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k hk1 hk2
      omega
    · intro _
      rfl
  | succ fuel ih =>
    rw [trialFast]
    by_cases hstop : p < d*d
    · rw [if_pos hstop]
      constructor
      · intro _ k hk _ hsq
        have hle := Nat.mul_le_mul hk hk
        omega
      · intro _
        rfl
    · rw [if_neg hstop]
      by_cases hdiv : d ∣ p
      · rw [if_pos hdiv]
        constructor
        · intro h
          contradiction
        · intro h
          exact False.elim (h d le_rfl (by omega) (by omega) hdiv)
      · rw [if_neg hdiv,ih]
        constructor
        · intro h k hdk hk hsq
          by_cases he : k = d
          · simpa [he] using hdiv
          · exact h k (by omega) (by omega) hsq
        · intro h k hk1 hk2 hsq
          exact h k (by omega) (by omega) hsq

def primeBase (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialFast p p 2

theorem primeBaseSpec (p : ℕ) : primeBase p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeBase,Bool.and_eq_true,decide_eq_true_eq,trialFastSpec]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd hle
    have hb := Nat.sqrt_le_self p
    exact h d hd (by omega) (Nat.le_sqrt.mp hle)
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d hd _ hs => h d hd (Nat.le_sqrt.mpr hs)⟩

/-! Bounded packed-prime refinement: every composite 3162 < p ≤ 10^7
has a prime divisor ≤3162. A single gcd with the complete small-prime
product tests that condition without repeating a trial loop. The literal
product is justified by an exact kernel-checked equality. Outside the
bounded range the original structural implementation is retained. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wheelPrimes : List ℕ := (List.range 3163).filter primeBase
def wheelProduct : ℕ := 1952288231512821180849646463497487476214232347748986339820014055776464158169445174047970249343163890929430735102219820579938650811754241901106777290051536058287051474958004410279067958928563142048627451093842406367932283832701969096584457579413403978288506971604621377100989295563542231026550233130051876833933448085456717603547193107087097047325102035205235118909032826488385522978588346190374675601855448855028216729159209512087765178051965172587704509672318033189817786661876310276494643750256981268216818871768968857927546903252872297344598211355909426808693501768545496722426362119494041140015281370123083639430695255569832283152435580436413736500284750844403094498264218487772944045881937195503990945335455040369998163702524369941298775250563694295976445472324714647210302517480104292484605108752380702285541182565527405826215315048444193910488487900907146780182364883690183328204863219962970336294131465733565890648901906395690802336892496004811650720101472963291871787799946920986402793630342966291478140936354122948126654996758898550880652644293883325872918877409573490195108483479598863870635475525128051915429532446493795828395551930103745831345901053085590129388383134516232453681714395488019594241207190891812647691455155799849091188927033026363892992557273741868946201829822849099042870215377987102756124481529776990
theorem wheelProductEq : wheelProduct = wheelPrimes.prod := by decide +kernel

theorem wheelPrimeMem (q : ℕ) :
    q ∈ wheelPrimes ↔ q.Prime ∧ q ≤ 3162 := by
  simp only [wheelPrimes, List.mem_filter, List.mem_range, primeBaseSpec]
  constructor
  · rintro ⟨hlt,hq⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq,hle⟩
    exact ⟨by omega,hq⟩

theorem wheelPrimeDvd {q : ℕ} (hq : q.Prime) (hle : q ≤ 3162) : q ∣ wheelProduct := by
  rw [wheelProductEq]
  exact List.dvd_prod ((wheelPrimeMem q).mpr ⟨hq,hle⟩)

theorem noLargePrimeDvdProd {p : ℕ} (hp : p.Prime) (hlarge : 3162 < p)
    (xs : List ℕ) (hxs : ∀ q ∈ xs, q.Prime ∧ q ≤ 3162) : ¬ p ∣ xs.prod := by
  induction xs with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro hd
    have hq := hxs q (by simp)
    rcases hp.dvd_mul.mp (show p ∣ q * qs.prod from by simpa only [List.prod_cons] using hd) with hdq | hds
    · have he := (Nat.prime_dvd_prime_iff_eq hp hq.1).mp hdq
      omega
    · exact ih (fun t ht => hxs t (List.mem_cons_of_mem q ht)) hds

def primeFast (p : ℕ) : Bool :=
  if p ≤ 3162 then primeBase p else
  if p ≤ 10000000 then Nat.gcd p wheelProduct == 1 else primeBase p

theorem primeFastSpec (p : ℕ) : primeFast p = true ↔ p.Prime := by
  by_cases hsmall : p ≤ 3162
  · simpa only [primeFast,if_pos hsmall] using primeBaseSpec p
  by_cases hcap : p ≤ 10000000
  · simp only [primeFast,if_neg hsmall,if_pos hcap,beq_iff_eq]
    constructor
    · intro hg
      by_contra hp
      have hpos : 0 < p := by omega
      have hq := Nat.minFac_prime (show p ≠ 1 by omega)
      have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self hpos hp
      have hle : p.minFac ≤ 3162 := by
        by_contra hn
        have hh : 3163 ≤ p.minFac := by omega
        have hm := Nat.mul_le_mul hh hh
        nlinarith only [hm,hsq,hcap]
      have hd := wheelPrimeDvd hq hle
      have hdg := Nat.dvd_gcd (Nat.minFac_dvd p) hd
      rw [hg] at hdg
      exact hq.not_dvd_one hdg
    · intro hp
      have hnd : ¬ p ∣ wheelProduct := by
        rw [wheelProductEq]
        exact noLargePrimeDvdProd hp (by omega) wheelPrimes
          (fun q hq => (wheelPrimeMem q).mp hq)
      exact hp.coprime_iff_not_dvd.mpr hnd
  · simpa only [primeFast,if_neg hsmall,if_neg hcap] using primeBaseSpec p

theorem packedPrimeControl : primeFast 9999991 = true := by decide +kernel
theorem packedCompositeControl : primeFast 9999999 = false := by decide +kernel
theorem packedSquareControl : primeFast (3137*3137) = false := by decide +kernel
theorem packedBoundaryControl : primeFast 3162 = false ∧ primeFast 3163 = true ∧
    primeFast 10000000 = false := by decide +kernel

#print axioms primeBase
#print axioms primeBaseSpec
#print axioms wheelPrimes
#print axioms wheelProduct
#print axioms wheelProductEq
#print axioms wheelPrimeMem
#print axioms wheelPrimeDvd
#print axioms noLargePrimeDvdProd
#print axioms packedPrimeControl
#print axioms packedCompositeControl
#print axioms packedSquareControl
#print axioms packedBoundaryControl

theorem primeFastEq (p : ℕ) : primeFast p = primeBit p := by
  apply Bool.eq_iff_iff.mpr
  exact (primeFastSpec p).trans (primeBitSpec p).symm

theorem binaryPowEq (b e m : ℕ) :
    binaryModPow b e m = rawPow b e m := by
  by_cases hm : m = 0
  · subst m
    have h := congrArg ZMod.val (binaryModPowCast b e 0)
    simpa only [ZMod.val_natCast, Nat.mod_zero, ← Nat.cast_pow, rawPow] using h
  · letI : NeZero m := ⟨hm⟩
    rw [binaryModPowReference, ← rawPowReference]

/-- Structurally recursive binary exponentiation. Fuel starts at e but
only logarithmically many calls are needed because the exponent halves.
The zero-fuel fallback is the exact reference, so no unchecked fuel premise. -/
def powFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b,e,m => rawPow b e m
  | fuel+1, b,e,m =>
    if e = 0 then 1 % m
    else
      let t := powFuel fuel b (e / 2) m
      let s := (t*t) % m
      if e % 2 = 0 then s else (s*(b % m)) % m

theorem powFuelEq (fuel b e m : ℕ) :
    powFuel fuel b e m = binaryModPow b e m := by
  induction fuel generalizing b e m with
  | zero => exact (binaryPowEq b e m).symm
  | succ fuel ih =>
    rw [powFuel,binaryModPow]
    by_cases he : e = 0
    · simp only [if_pos he]
    · simp only [if_neg he,ih]

def powFast (b e m : ℕ) : ℕ := powFuel e b e m

theorem powFastEq (b e m : ℕ) : powFast b e m = rawPow b e m := by
  exact (powFuelEq e b e m).trans (binaryPowEq b e m)

def factorFast (n : ℕ) (f : Factors) : Bool :=
  nodupBit f.keys &&
    (f.keys.all (fun p => primeFast p && decide (0 < f.exponent p)) &&
      ((f.keys.map (fun p => p ^ f.exponent p)).prod == n))

def rootFast (p l r : ℕ) : Bool :=
  decide (1 < r) && (decide (r < p) && (powFast r l p == 1))

def rootGuardFast (p l r : ℕ) : Bool :=
  if l ∣ p-1 then rootFast p l r else true

def rowFast (p l r b k : ℕ) : Bool :=
  if l ∣ p-1 then powFast r k p == powFast b ((p-1)/l) p
  else powFast b (p-1) (p^2) == 1+p*k

def rowsFast (n l y : ℕ) (ks : List ℕ) (c : RankData) : Bool :=
  ks.all (fun i =>
    primeFast (c.label i) && (decide (c.label i ≤ y) &&
      ((Nat.gcd (c.label i) n == 1) &&
        ks.all (fun p => decide (c.entry i p < l) &&
          rowFast p l (c.root p) (c.label i) (c.entry i p)))))

def fullFast (n l y : ℕ) (f : Factors) (c : RankData) : Bool :=
  let ks := rawActive f l
  decide (3 ≤ n) && (primeFast l && (decide (3 ≤ l) &&
    (factorFast n f &&
      (ks.all (fun p => rootGuardFast p l (c.root p)) &&
        (rowsFast n l y ks c && rawInverse l ks c)))))

theorem factorFastEq (n : ℕ) (f : Factors) :
    factorFast n f = rawFactorCheck n f := by
  simp only [factorFast, rawFactorCheck, primeFastEq]

theorem rootFastEq (p l r : ℕ) : rootFast p l r = rawRoot p l r := by
  simp only [rootFast,rawRoot,powFastEq]

theorem rootGuardFastEq (p l r : ℕ) :
    rootGuardFast p l r = rawRootGuard p l r := by
  simp only [rootGuardFast,rawRootGuard,rootFastEq]

theorem rowFastEq (p l r b k : ℕ) :
    rowFast p l r b k = rawRow p l r b k := by
  simp only [rowFast,rawRow,powFastEq]

theorem rowsFastEq (n l y : ℕ) (ks : List ℕ) (c : RankData) :
    rowsFast n l y ks c = rawRows n l y ks c := by
  simp only [rowsFast,rawRows,primeFastEq,rowFastEq]

theorem fullFastEq (n l y : ℕ) (f : Factors) (c : RankData) :
    fullFast n l y f c = rawFullCheck n l y f c := by
  simp only [fullFast,rawFullCheck,primeFastEq,factorFastEq,rootGuardFastEq,rowsFastEq]

theorem fullFastSound {n l y : ℕ} (f : Factors) (c : RankData)
    (h : fullFast n l y f c = true) :
    ¬ ∃ ψ : DirichletCharacter ℂ n, orderOf ψ = l ∧
      ∀ u ∈ smallPrimeUnits n y, ψ u = 1 := by
  rw [fullFastEq] at h
  exact rawFullSound f c h

-- Concrete kernel smoke controls. These do not depend on the producer.
theorem fastPrimeSmoke : primeFast 97 = true ∧ primeFast 91 = false := by decide
theorem fastPowerSmoke : powFast 3 65537 97 = rawPow 3 65537 97 := by
  exact powFastEq _ _ _
theorem fastPowerReduction : powFast 3 65537 97 = 86 := by decide
def fastSmokeFactors : Factors := ⟨[7],fun _ => 1⟩
def fastSmokeRank : RankData := ⟨fun _ => 2,fun _ => 3,fun _ _ => 1,fun _ _ => 1⟩
theorem fastFullSmoke : fullFast 7 3 13 fastSmokeFactors fastSmokeRank = true := by decide
theorem fastRejectSmoke :
    fullFast 7 3 13 fastSmokeFactors {fastSmokeRank with inverse := fun _ _ => 0} = false := by decide

#print axioms primeFast
#print axioms primeFastSpec
#print axioms primeFastEq
#print axioms binaryPowEq
#print axioms factorFast
#print axioms rootFast
#print axioms rootGuardFast
#print axioms rowFast
#print axioms rowsFast
#print axioms fullFast
#print axioms factorFastEq
#print axioms rootFastEq
#print axioms rootGuardFastEq
#print axioms rowFastEq
#print axioms rowsFastEq
#print axioms fullFastEq
#print axioms fullFastSound
#print axioms fastPrimeSmoke
#print axioms fastPowerSmoke
#print axioms fastPowerReduction
#print axioms fastFullSmoke
#print axioms fastRejectSmoke
#print axioms trialFast
#print axioms trialFastSpec
#print axioms powFuel
#print axioms powFuelEq
#print axioms powFast
#print axioms powFastEq
end FM06.Fast
