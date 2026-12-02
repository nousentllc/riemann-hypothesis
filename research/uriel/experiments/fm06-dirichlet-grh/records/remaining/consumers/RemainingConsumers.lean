import Chunk0Consumers
import LowerClosed1
import LowerClosed2
import LowerClosed3
set_option exponentiation.threshold 4096
namespace FM06.FinalFinite
theorem finite (q : ℕ) (hq3 : 3 ≤ q) (hq : q < 2 ^ 2500) : LLS.Good2 q := by
  rcases lt_or_ge q (2 ^ 17) with h | h
  · exact FM06.Chunk0.good2_below131072 q hq3 h
  rcases lt_or_ge q (2 ^ 18) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C1.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 19) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C2.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 20) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C3.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 21) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C4.closed q (by omega) h
  rcases lt_or_ge q (3145728) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C5.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 22) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C6.closed q (by omega) h
  rcases lt_or_ge q (6291456) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C7.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 23) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C8.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 24) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C9.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 25) with h | h
  · exact LLS.Check.checkChunk_sound FM06.Lower.C10.closed q (by omega) h
  rcases lt_or_ge q (2 ^ 26) with h | h
  · exact LLS.Check.checkChunk_sound FM06.C11.chunk11 q (by omega) h
  rcases lt_or_ge q (2 ^ 27) with h | h
  · exact LLS.Check.checkChunk_sound W03Uniform.Chunk12.chunk12_ok q (by omega) h
  rcases lt_or_ge q (2 ^ 100) with h | h
  · exact LLS.Check.checkChunk_sound FM06.C13.chunk13 q (by omega) h
  exact FM06.Dyadic.whole q h hq

theorem bach
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    Ankeny.BachSubgroupBound 2 := by
  intro q _ H hH
  rcases lt_or_ge q 3 with h3 | h3
  · exact absurd (Ankeny.subgroup_eq_top_of_le_two (by omega) H) hH
  rcases lt_or_ge q (2 ^ 2500) with h | h
  · exact LLS.bach_of_good2 hGRH q (finite q h3 h) H hH
  · exact LLS.bach_tail2 hGRH q h H hH

theorem miller
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    Miller.MillerStatement 2 :=
  Miller.miller_of_bach (bach hGRH)

theorem field1 : LLS.Check.checkChunk 1024 10 (2 ^ 17) (2 ^ 18) = true :=
  FM06.Lower.C1.closed
#check LLS.chunk2_ok_1
#print axioms field1

theorem field2 : LLS.Check.checkChunk 1024 10 (2 ^ 18) (2 ^ 19) = true :=
  FM06.Lower.C2.closed
#check LLS.chunk2_ok_2
#print axioms field2

theorem field3 : LLS.Check.checkChunk 1024 10 (2 ^ 19) (2 ^ 20) = true :=
  FM06.Lower.C3.closed
#check LLS.chunk2_ok_3
#print axioms field3

#check finite
#check bach
#check miller
#print axioms FM06.Chunk0.Consumers.finite
#print axioms finite
#print axioms FM06.Chunk0.Consumers.bach
#print axioms bach
#print axioms FM06.Chunk0.Consumers.miller
#print axioms miller

end FM06.FinalFinite
