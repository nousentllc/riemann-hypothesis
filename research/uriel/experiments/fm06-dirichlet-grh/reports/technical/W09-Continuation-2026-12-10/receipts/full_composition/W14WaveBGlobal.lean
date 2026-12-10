import W14WaveBFinite
import W09SharpAssembly

/-! Compose the actual accepted full100 finite theorem with the uniform-tail
adapter in one Lean environment. The two analytic propositions remain explicit. -/
namespace FM06.WaveB.FullComposition
open FM06.Obstruction FM06.W09

theorem globalSharp (hm : Global.MiddlePremises) (hLLS : Global.LLSOutside)
    (n : ℕ) (hn : 3 ≤ n) : Global.SharpWitness n :=
  TailAdapter.globalSharp FM06.WaveB.finitePremise hm hLLS n hn

theorem globalSharpEquality (hm : Global.MiddlePremises)
    (hLLS : Global.LLSOutside) (n : ℕ) (hn : 3 ≤ n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) ≤ sharpBound n ∧
      ((y : ℝ) = sharpBound n ↔ n = 3) :=
  SharpAssembly.globalSharpEquality FM06.WaveB.finitePremise hm hLLS n hn

theorem globalStrict (hm : Global.MiddlePremises) (hLLS : Global.LLSOutside)
    (n : ℕ) (hn : 3 < n) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y : ℝ) < sharpBound n :=
  SharpAssembly.globalStrict FM06.WaveB.finitePremise hm hLLS n hn

theorem weakUniversalIffCoefficient (hm : Global.MiddlePremises)
    (hLLS : Global.LLSOutside) (c : ℝ) :
    Global.WeakUniversal c ↔ sharpConstant ≤ c :=
  SharpAssembly.weakUniversalIffCoefficient FM06.WaveB.finitePremise hm hLLS c

set_option pp.fullNames true
#check (FM06.WaveB.finitePremise : Global.FinitePremise)
#print axioms FM06.WaveB.finitePremise
#check (TailAdapter.tailArithmetic : Global.TailArithmetic)
#print axioms TailAdapter.tailArithmetic
#check globalSharp
#print axioms globalSharp
#check globalSharpEquality
#print axioms globalSharpEquality
#check globalStrict
#print axioms globalStrict
#check weakUniversalIffCoefficient
#print axioms weakUniversalIffCoefficient
end FM06.WaveB.FullComposition
