import FM06.PrimeOrder
import W09Elementary

/-! W09 global logical envelope. No analytic theorem is assumed as a Lean axiom.
Every analytic obligation is an explicit proposition argument. -/
namespace FM06.W09.Global
open FM06.Obstruction FM06.W09
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def SharpWitness (n : ℕ) : Prop :=
  ∃ y : ℕ, ¬ generationFails n y ∧ (y:ℝ) ≤ sharpBound n ∧
    (3<n → (y:ℝ) < sharpBound n)

def FinitePremise : Prop :=
  ∀ n : ℕ, 3≤n → n≤10000000 → SharpWitness n

/-- Exact 12-cell obligations from the explicit-formula certificate. The
integer cutoff is the floor of c times the square of the left log endpoint. -/
structure MiddlePremises : Prop where
  cell1 : ∀ n : ℕ, 16.11809565095832≤Real.log (n:ℝ) → Real.log (n:ℝ)≤17.095055336743457 → ¬ generationFails n 430
  cell2 : ∀ n : ℕ, 17.095055336743457≤Real.log (n:ℝ) → Real.log (n:ℝ)≤18.3639593609273 → ¬ generationFails n 484
  cell3 : ∀ n : ℕ, 18.3639593609273≤Real.log (n:ℝ) → Real.log (n:ℝ)≤19.70783787010705 → ¬ generationFails n 558
  cell4 : ∀ n : ℕ, 19.70783787010705≤Real.log (n:ℝ) → Real.log (n:ℝ)≤21.47053685576734 → ¬ generationFails n 643
  cell5 : ∀ n : ℕ, 21.47053685576734≤Real.log (n:ℝ) → Real.log (n:ℝ)≤23.473546180345075 → ¬ generationFails n 763
  cell6 : ∀ n : ℕ, 23.473546180345075≤Real.log (n:ℝ) → Real.log (n:ℝ)≤26.021830899046545 → ¬ generationFails n 913
  cell7 : ∀ n : ℕ, 26.021830899046545≤Real.log (n:ℝ) → Real.log (n:ℝ)≤29.160643441257857 → ¬ generationFails n 1122
  cell8 : ∀ n : ℕ, 29.160643441257857≤Real.log (n:ℝ) → Real.log (n:ℝ)≤32.98611183922858 → ¬ generationFails n 1409
  cell9 : ∀ n : ℕ, 32.98611183922858≤Real.log (n:ℝ) → Real.log (n:ℝ)≤37.50999337381991 → ¬ generationFails n 1803
  cell10 : ∀ n : ℕ, 37.50999337381991≤Real.log (n:ℝ) → Real.log (n:ℝ)≤43.15858408894152 → ¬ generationFails n 2331
  cell11 : ∀ n : ℕ, 43.15858408894152≤Real.log (n:ℝ) → Real.log (n:ℝ)≤50.05375811833818 → ¬ generationFails n 3086
  cell12 : ∀ n : ℕ, 50.05375811833818≤Real.log (n:ℝ) → Real.log (n:ℝ)≤58.04575811833818 → ¬ generationFails n 4151

theorem floorEndpoint (L : ℝ) (y : ℕ) (hL : 0≤L)
    (hlo : (y:ℝ)*((1098612289:ℝ)/1000000000)^2 < 2*L^2)
    (hhi : 2*L^2 < ((y:ℝ)+1)*((1098612288:ℝ)/1000000000)^2) :
    (y:ℝ)<sharpConstant*L^2 ∧ sharpConstant*L^2<(y:ℝ)+1 := by
  have hl := log3Bounds.1
  have hu := log3Bounds.2
  have h3 : 0<Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have hsq0 := sq_pos_of_pos h3
  have hslo := mul_le_mul hl hl (by norm_num : (0:ℝ)≤1098612288/1000000000) h3.le
  have hshi := mul_le_mul hu hu h3.le (by norm_num : (0:ℝ)≤1098612289/1000000000)
  have h1 := mul_le_mul_of_nonneg_left hshi (by positivity : 0≤(y:ℝ))
  have h2 := mul_le_mul_of_nonneg_left hslo (by positivity : 0≤(y:ℝ)+1)
  unfold sharpConstant
  rw [div_mul_eq_mul_div]
  constructor
  · apply (lt_div_iff₀ hsq0).2
    nlinarith only [h1,hlo]
  · apply (div_lt_iff₀ hsq0).2
    nlinarith only [h2,hhi]

theorem endpointStrictTransfer {L : ℝ} {y n : ℕ} (hL : 0≤L)
    (hlo : L≤Real.log (n:ℝ)) (hy : (y:ℝ)<sharpConstant*L^2) :
    (y:ℝ)<sharpBound n := by
  have hc : 0≤sharpConstant := by unfold sharpConstant; positivity
  have hsq := mul_le_mul hlo hlo hL (hL.trans hlo)
  have hs := mul_le_mul_of_nonneg_left hsq hc
  exact hy.trans_le (by simpa [pow_two,sharpBound] using hs)

theorem cell1Endpoint :
    (430:ℝ)<sharpConstant*(16.11809565095832:ℝ)^2 ∧
    sharpConstant*(16.11809565095832:ℝ)^2<(430:ℝ)+1 := by
  exact floorEndpoint (16.11809565095832:ℝ) 430 (by norm_num) (by norm_num) (by norm_num)

theorem cell2Endpoint :
    (484:ℝ)<sharpConstant*(17.095055336743457:ℝ)^2 ∧
    sharpConstant*(17.095055336743457:ℝ)^2<(484:ℝ)+1 := by
  exact floorEndpoint (17.095055336743457:ℝ) 484 (by norm_num) (by norm_num) (by norm_num)

theorem cell3Endpoint :
    (558:ℝ)<sharpConstant*(18.3639593609273:ℝ)^2 ∧
    sharpConstant*(18.3639593609273:ℝ)^2<(558:ℝ)+1 := by
  exact floorEndpoint (18.3639593609273:ℝ) 558 (by norm_num) (by norm_num) (by norm_num)

theorem cell4Endpoint :
    (643:ℝ)<sharpConstant*(19.70783787010705:ℝ)^2 ∧
    sharpConstant*(19.70783787010705:ℝ)^2<(643:ℝ)+1 := by
  exact floorEndpoint (19.70783787010705:ℝ) 643 (by norm_num) (by norm_num) (by norm_num)

theorem cell5Endpoint :
    (763:ℝ)<sharpConstant*(21.47053685576734:ℝ)^2 ∧
    sharpConstant*(21.47053685576734:ℝ)^2<(763:ℝ)+1 := by
  exact floorEndpoint (21.47053685576734:ℝ) 763 (by norm_num) (by norm_num) (by norm_num)

theorem cell6Endpoint :
    (913:ℝ)<sharpConstant*(23.473546180345075:ℝ)^2 ∧
    sharpConstant*(23.473546180345075:ℝ)^2<(913:ℝ)+1 := by
  exact floorEndpoint (23.473546180345075:ℝ) 913 (by norm_num) (by norm_num) (by norm_num)

theorem cell7Endpoint :
    (1122:ℝ)<sharpConstant*(26.021830899046545:ℝ)^2 ∧
    sharpConstant*(26.021830899046545:ℝ)^2<(1122:ℝ)+1 := by
  exact floorEndpoint (26.021830899046545:ℝ) 1122 (by norm_num) (by norm_num) (by norm_num)

theorem cell8Endpoint :
    (1409:ℝ)<sharpConstant*(29.160643441257857:ℝ)^2 ∧
    sharpConstant*(29.160643441257857:ℝ)^2<(1409:ℝ)+1 := by
  exact floorEndpoint (29.160643441257857:ℝ) 1409 (by norm_num) (by norm_num) (by norm_num)

theorem cell9Endpoint :
    (1803:ℝ)<sharpConstant*(32.98611183922858:ℝ)^2 ∧
    sharpConstant*(32.98611183922858:ℝ)^2<(1803:ℝ)+1 := by
  exact floorEndpoint (32.98611183922858:ℝ) 1803 (by norm_num) (by norm_num) (by norm_num)

theorem cell10Endpoint :
    (2331:ℝ)<sharpConstant*(37.50999337381991:ℝ)^2 ∧
    sharpConstant*(37.50999337381991:ℝ)^2<(2331:ℝ)+1 := by
  exact floorEndpoint (37.50999337381991:ℝ) 2331 (by norm_num) (by norm_num) (by norm_num)

theorem cell11Endpoint :
    (3086:ℝ)<sharpConstant*(43.15858408894152:ℝ)^2 ∧
    sharpConstant*(43.15858408894152:ℝ)^2<(3086:ℝ)+1 := by
  exact floorEndpoint (43.15858408894152:ℝ) 3086 (by norm_num) (by norm_num) (by norm_num)

theorem cell12Endpoint :
    (4151:ℝ)<sharpConstant*(50.05375811833818:ℝ)^2 ∧
    sharpConstant*(50.05375811833818:ℝ)^2<(4151:ℝ)+1 := by
  exact floorEndpoint (50.05375811833818:ℝ) 4151 (by norm_num) (by norm_num) (by norm_num)

theorem middleAssembly (hm : MiddlePremises) (n : ℕ)
    (hn : 10000000<n) (hL : Real.log (n:ℝ)≤58) : SharpWitness n := by
  have hcast : (10000001:ℝ)≤(n:ℝ) := by exact_mod_cast (show 10000001≤n by omega)
  have hlo := middleStarts.le.trans (Real.log_le_log (by norm_num : (0:ℝ)<10000001) hcast)
  have cover := middleCellCover (Real.log (n:ℝ)) hlo hL
  rcases cover with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · have hy := endpointStrictTransfer (n:=n) (y:=430) (L:=16.11809565095832) (by norm_num) h1.1 cell1Endpoint.1
    exact ⟨430,hm.cell1 n h1.1 h1.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=484) (L:=17.095055336743457) (by norm_num) h2.1 cell2Endpoint.1
    exact ⟨484,hm.cell2 n h2.1 h2.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=558) (L:=18.3639593609273) (by norm_num) h3.1 cell3Endpoint.1
    exact ⟨558,hm.cell3 n h3.1 h3.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=643) (L:=19.70783787010705) (by norm_num) h4.1 cell4Endpoint.1
    exact ⟨643,hm.cell4 n h4.1 h4.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=763) (L:=21.47053685576734) (by norm_num) h5.1 cell5Endpoint.1
    exact ⟨763,hm.cell5 n h5.1 h5.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=913) (L:=23.473546180345075) (by norm_num) h6.1 cell6Endpoint.1
    exact ⟨913,hm.cell6 n h6.1 h6.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=1122) (L:=26.021830899046545) (by norm_num) h7.1 cell7Endpoint.1
    exact ⟨1122,hm.cell7 n h7.1 h7.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=1409) (L:=29.160643441257857) (by norm_num) h8.1 cell8Endpoint.1
    exact ⟨1409,hm.cell8 n h8.1 h8.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=1803) (L:=32.98611183922858) (by norm_num) h9.1 cell9Endpoint.1
    exact ⟨1803,hm.cell9 n h9.1 h9.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=2331) (L:=37.50999337381991) (by norm_num) h10.1 cell10Endpoint.1
    exact ⟨2331,hm.cell10 n h10.1 h10.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=3086) (L:=43.15858408894152) (by norm_num) h11.1 cell11Endpoint.1
    exact ⟨3086,hm.cell11 n h11.1 h11.2,hy.le,fun _=>hy⟩
  · have hy := endpointStrictTransfer (n:=n) (y:=4151) (L:=50.05375811833818) (by norm_num) h12.1 cell12Endpoint.1
    exact ⟨4151,hm.cell12 n h12.1 h12.2,hy.le,fun _=>hy⟩

noncomputable def llsB (q : ℕ) : ℝ :=
  max 0 (2*Real.log (Real.log (q:ℝ))+3+
    2*(q.primeFactors.card:ℝ)*(Real.log (Real.log (q:ℝ)))^2/Real.log (q:ℝ)-
    2*max 0 (2*Real.log (Real.log (q:ℝ))-8/5-
      ∑ p∈q.primeFactors, Real.log (p:ℝ)/((p:ℝ)-1)))

noncomputable def llsBound (q : ℕ) : ℝ :=
  (Real.log (q:ℝ)+llsB q)^2

/-- Exact outside-subgroup conclusion of LLS Theorem 1.1(1) under GRH.
Stated as a proposition, not as an axiom or claimed formalization of GRH. -/
def LLSOutside : Prop :=
  ∀ q : ℕ, 3000≤q → ∀ H : Subgroup (ZMod q)ˣ, H≠⊤ →
    ∃ (p : ℕ) (u : (ZMod q)ˣ), p.Prime ∧ (u : ZMod q)=(p : ZMod q) ∧
      u∉H ∧ (p:ℝ)≤llsBound q

/-- Bind the uniform-tail numerical comparison and its domain guard. -/
def TailArithmetic : Prop :=
  ∀ q : ℕ, 58≤Real.log (q:ℝ) → 3000≤q ∧ llsBound q<sharpBound q

theorem tailAssembly (hLLS : LLSOutside) (hT : TailArithmetic) (q : ℕ)
    (hL : 58≤Real.log (q:ℝ)) : SharpWitness q := by
  obtain ⟨hq,hstrict⟩ := hT q hL
  let y : ℕ := Nat.floor (llsBound q)
  have hb : 0≤llsBound q := by unfold llsBound; positivity
  have hy : (y:ℝ)<sharpBound q := (Nat.floor_le hb).trans_lt hstrict
  refine ⟨y,?_,hy.le,fun _=>hy⟩
  intro hfail
  have hH : Subgroup.closure (smallPrimeUnits q y) ≠ ⊤ := hfail
  obtain ⟨p,u,hp,hu,hout,hpB⟩ := hLLS q hq _ hH
  have hpY : p≤y := Nat.le_floor hpB
  exact hout (Subgroup.subset_closure ⟨p,hp,hpY,hu⟩)

theorem globalSharp (hf : FinitePremise) (hm : MiddlePremises)
    (hLLS : LLSOutside) (hT : TailArithmetic) (n : ℕ) (hn : 3≤n) :
    SharpWitness n := by
  by_cases hB : n≤10000000
  · exact hf n hn hB
  · by_cases hL : Real.log (n:ℝ)≤58
    · exact middleAssembly hm n (by omega) hL
    · exact tailAssembly hLLS hT n (by linarith)

/-- The lower-bound witness requires no analytic hypothesis, finite table,
or Dirichlet character enumeration. There are no primes below 2, and -1
modulo 3 is a unit distinct from the identity. -/
theorem belowTwoFails (y : ℕ) (hy : y<2) : generationFails 3 y := by
  have he : smallPrimeUnits 3 y = ∅ := by
    ext u
    simp only [smallPrimeUnits,Set.mem_setOf_eq,Set.mem_empty_iff_false]
    constructor
    · rintro ⟨p,hp,hpy,_⟩
      have := hp.two_le
      omega
    · intro h
      exact h.elim
  unfold generationFails
  rw [he,Subgroup.closure_empty]
  intro h
  let u := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 3)
  have ht : u ∈ (⊤ : Subgroup (ZMod 3)ˣ) := Subgroup.mem_top u
  have hb : u ∈ (⊥ : Subgroup (ZMod 3)ˣ) := by rw [h]; exact ht
  have h1 : u=1 := Subgroup.mem_bot.mp hb
  have h2 := congrArg (fun a : (ZMod 3)ˣ => (a : ZMod 3)) h1
  have hval : (u:ZMod 3)=(2:ZMod 3) := ZMod.coe_unitOfCoprime _ _
  rw [hval,Units.val_one] at h2
  exact (by decide : (2:ZMod 3)≠1) h2

def WeakUniversal (c : ℝ) : Prop :=
  ∀ n : ℕ, 3≤n → ∃ y : ℕ, ¬generationFails n y ∧ (y:ℝ)≤c*(Real.log (n:ℝ))^2

theorem coefficientLower (c : ℝ) (h : WeakUniversal c) : sharpConstant≤c := by
  obtain ⟨y,hy,hc⟩ := h 3 (by decide)
  have h2 : 2≤y := by
    by_contra hn
    exact hy (belowTwoFails y (by omega))
  have h2' : (2:ℝ)≤(y:ℝ) := by exact_mod_cast h2
  unfold sharpConstant
  apply (div_le_iff₀ (sq_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<3)))).2
  exact h2'.trans hc

#print axioms SharpWitness
#print axioms FinitePremise
#print axioms MiddlePremises
#print axioms floorEndpoint
#print axioms endpointStrictTransfer
#print axioms cell1Endpoint
#print axioms cell2Endpoint
#print axioms cell3Endpoint
#print axioms cell4Endpoint
#print axioms cell5Endpoint
#print axioms cell6Endpoint
#print axioms cell7Endpoint
#print axioms cell8Endpoint
#print axioms cell9Endpoint
#print axioms cell10Endpoint
#print axioms cell11Endpoint
#print axioms cell12Endpoint
#print axioms middleAssembly
#print axioms llsB
#print axioms llsBound
#print axioms LLSOutside
#print axioms TailArithmetic
#print axioms tailAssembly
#print axioms globalSharp
#print axioms belowTwoFails
#print axioms WeakUniversal
#print axioms coefficientLower
end FM06.W09.Global
