import DischargedApplications
import UnlimitedCutoff

namespace FM06.Primality

/-- The terminating exact Miller reference decides primality on every natural input. -/
theorem decidesPrime (n : ℕ) : FM06.LogGap.unlimitedMiller n = true ↔ n.Prime :=
  FM06.LogGap.unlimitedMiller_iff_prime FM06.ProviderReplay.bach n

#print decidesPrime
#print axioms decidesPrime
end FM06.Primality
