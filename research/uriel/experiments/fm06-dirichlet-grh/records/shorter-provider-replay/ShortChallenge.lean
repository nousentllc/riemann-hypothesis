import BoundStatements

namespace FM06.ShortProvider

theorem bach : Ankeny.BachSubgroupBound 2 := by sorry

theorem miller : Miller.MillerStatement 2 := by sorry

end FM06.ShortProvider

axiom FM06.LogGap.unlimitedMiller : ℕ → Bool

theorem FM06.ShortProvider.decidesPrime (n : ℕ) :
    FM06.LogGap.unlimitedMiller n = true ↔ n.Prime := by sorry
