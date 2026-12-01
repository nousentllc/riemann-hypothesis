import LowerGrouped4
-- Local replacement of field 11 in the previously checked conditional construction. Adapted from pinned LLS Finite2.
import Consumers11
import Closed11
import Consumers
import FullChunk
import LLS.Bach2.Main2
set_option exponentiation.threshold 4096
namespace FM06.LowerFinal4
theorem finite (q : ℕ) (hq3 : 3 ≤ q) (hq : q < 2 ^ 2500) : LLS.Good2 q := by
  rcases lt_or_ge q (2 ^ 17) with h | h
  · exact LLS.Check.checkChunk_sound LLS.chunk2_ok_0 q (by omega) h
  rcases lt_or_ge q (2 ^ 18) with h | h
  · exact LLS.Check.checkChunk_sound LLS.chunk2_ok_1 q (by omega) h
  rcases lt_or_ge q (2 ^ 19) with h | h
  · exact LLS.Check.checkChunk_sound LLS.chunk2_ok_2 q (by omega) h
  rcases lt_or_ge q (2 ^ 20) with h | h
  · exact LLS.Check.checkChunk_sound LLS.chunk2_ok_3 q (by omega) h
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


#print axioms FM06.C11.bach
#print axioms FM06.C11.miller
#check bach
#check miller
#print axioms LLS.bach2_of_GRH
#print axioms LLS.miller2_of_GRH
#print axioms finite
#print axioms bach
#print axioms miller
end FM06.LowerFinal4
