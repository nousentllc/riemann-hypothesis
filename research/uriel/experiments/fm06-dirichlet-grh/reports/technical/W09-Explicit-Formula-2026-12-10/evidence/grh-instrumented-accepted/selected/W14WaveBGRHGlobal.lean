import W14WaveBFinite
import W09SharpAssembly
import W09LLSFromGRH

/-! Compose the actual accepted full100 finite theorem with the uniform-tail
adapter in one Lean environment. The middle exclusions and precise Dirichlet nonvanishing hypothesis remain explicit. -/
namespace FM06.WaveB.GRHComposition
open FM06.Obstruction FM06.W09

theorem globalSharp (hm : Global.MiddlePremises) (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (n : ℕ) (hn : 3 ≤ n) : Global.SharpWitness n :=
  TailAdapter.globalSharp FM06.WaveB.finitePremise hm (LLSAdapter.llsOutsideOfGRH hGRH) n hn

theorem globalSharpEquality (hm : Global.MiddlePremises)
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (n : ℕ) (hn : 3 ≤ n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) ≤ sharpBound n ∧
      ((y : ℝ) = sharpBound n ↔ n = 3) :=
  SharpAssembly.globalSharpEquality FM06.WaveB.finitePremise hm (LLSAdapter.llsOutsideOfGRH hGRH) n hn

theorem globalStrict (hm : Global.MiddlePremises) (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    (n : ℕ) (hn : 3 < n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) < sharpBound n :=
  SharpAssembly.globalStrict FM06.WaveB.finitePremise hm (LLSAdapter.llsOutsideOfGRH hGRH) n hn

theorem weakUniversalIffCoefficient (hm : Global.MiddlePremises)
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (c : ℝ) :
    Global.WeakUniversal c ↔ sharpConstant ≤ c :=
  SharpAssembly.weakUniversalIffCoefficient FM06.WaveB.finitePremise hm (LLSAdapter.llsOutsideOfGRH hGRH) c

set_option pp.fullNames true
#check (FM06.WaveB.finitePremise : Global.FinitePremise)
#print axioms FM06.WaveB.finitePremise
#check (TailAdapter.tailArithmetic : Global.TailArithmetic)
#print axioms TailAdapter.tailArithmetic
#check (LLSAdapter.llsOutsideOfGRH :
  Erdos985.DirichletLNonvanishingRightOfHalf → Global.LLSOutside)
#print axioms LLSAdapter.llsOutsideOfGRH
#check globalSharp
#print axioms globalSharp
#check globalSharpEquality
#print axioms globalSharpEquality
#check globalStrict
#print axioms globalStrict
#check weakUniversalIffCoefficient
#print axioms weakUniversalIffCoefficient
end FM06.WaveB.GRHComposition
