/-
Derived from LLS/Compute2 and LLS/Bach2/Finite2 at 649ccd812871bba1c41e7a9783ac267d4bdce574.
Upstream root license: GPL-3.0; license text retained under licenses/LLS-GPL-3.0.txt.
This exposes the original checker obligations as explicit hypotheses. It does NOT solve them.
-/
import LLS.Bach2.Core
import LLS.Bach2.Sound
import Ankeny.LeastNonresidue
import Miller.Reduction

set_option exponentiation.threshold 4096
namespace FM06

structure FiniteCertificates : Prop where
  c0 : LLS.Check.checkChunk 1024 10 (3) (2 ^ 17) = true
  c1 : LLS.Check.checkChunk 1024 10 (2 ^ 17) (2 ^ 18) = true
  c2 : LLS.Check.checkChunk 1024 10 (2 ^ 18) (2 ^ 19) = true
  c3 : LLS.Check.checkChunk 1024 10 (2 ^ 19) (2 ^ 20) = true
  c4 : LLS.Check.checkChunk 1024 10 (2 ^ 20) (2 ^ 21) = true
  c5 : LLS.Check.checkChunk 1024 10 (2 ^ 21) (3145728) = true
  c6 : LLS.Check.checkChunk 1024 10 (3145728) (2 ^ 22) = true
  c7 : LLS.Check.checkChunk 1024 10 (2 ^ 22) (6291456) = true
  c8 : LLS.Check.checkChunk 1024 10 (6291456) (2 ^ 23) = true
  c9 : LLS.Check.checkChunk 1024 10 (2 ^ 23) (2 ^ 24) = true
  c10 : LLS.Check.checkChunk 1024 10 (2 ^ 24) (2 ^ 25) = true
  c11 : LLS.Check.checkChunk 1024 10 (2 ^ 25) (2 ^ 26) = true
  c12 : LLS.Check.checkChunk 1024 10 (2 ^ 26) (2 ^ 27) = true
  c13 : LLS.Check.checkChunk 1024 4 (2 ^ 27) (2 ^ 100) = true
  c14 : LLS.Check.checkChunk 64 0 (2 ^ 100) (2 ^ 2500) = true

theorem good2_range_from_certificates (cert : FiniteCertificates) (q : ℕ) (hq3 : 3 ≤ q) (hq : q < 2 ^ 2500) : LLS.Good2 q := by
  rcases lt_or_ge q (2 ^ 17) with h | h
  · exact LLS.Check.checkChunk_sound cert.c0 q (by omega) h
  rcases lt_or_ge q (2 ^ 18) with h | h
  · exact LLS.Check.checkChunk_sound cert.c1 q (by omega) h
  rcases lt_or_ge q (2 ^ 19) with h | h
  · exact LLS.Check.checkChunk_sound cert.c2 q (by omega) h
  rcases lt_or_ge q (2 ^ 20) with h | h
  · exact LLS.Check.checkChunk_sound cert.c3 q (by omega) h
  rcases lt_or_ge q (2 ^ 21) with h | h
  · exact LLS.Check.checkChunk_sound cert.c4 q (by omega) h
  rcases lt_or_ge q (3145728) with h | h
  · exact LLS.Check.checkChunk_sound cert.c5 q (by omega) h
  rcases lt_or_ge q (2 ^ 22) with h | h
  · exact LLS.Check.checkChunk_sound cert.c6 q (by omega) h
  rcases lt_or_ge q (6291456) with h | h
  · exact LLS.Check.checkChunk_sound cert.c7 q (by omega) h
  rcases lt_or_ge q (2 ^ 23) with h | h
  · exact LLS.Check.checkChunk_sound cert.c8 q (by omega) h
  rcases lt_or_ge q (2 ^ 24) with h | h
  · exact LLS.Check.checkChunk_sound cert.c9 q (by omega) h
  rcases lt_or_ge q (2 ^ 25) with h | h
  · exact LLS.Check.checkChunk_sound cert.c10 q (by omega) h
  rcases lt_or_ge q (2 ^ 26) with h | h
  · exact LLS.Check.checkChunk_sound cert.c11 q (by omega) h
  rcases lt_or_ge q (2 ^ 27) with h | h
  · exact LLS.Check.checkChunk_sound cert.c12 q (by omega) h
  rcases lt_or_ge q (2 ^ 100) with h | h
  · exact LLS.Check.checkChunk_sound cert.c13 q (by omega) h
  exact LLS.Check.checkChunk_sound cert.c14 q h hq

theorem bach2_of_GRH_of_certificates
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (cert : FiniteCertificates) :
    Ankeny.BachSubgroupBound 2 := by
  intro q _ H hH
  rcases lt_or_ge q 3 with h3 | h3
  · exact absurd (Ankeny.subgroup_eq_top_of_le_two (by omega) H) hH
  rcases lt_or_ge q (2 ^ 2500) with h | h
  · exact LLS.bach_of_good2 hGRH q (good2_range_from_certificates cert q h3 h) H hH
  · exact LLS.bach_tail2 hGRH q h H hH

theorem miller2_of_GRH_of_certificates
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (cert : FiniteCertificates) :
    Miller.MillerStatement 2 :=
  Miller.miller_of_bach (bach2_of_GRH_of_certificates hGRH cert)

#print axioms good2_range_from_certificates
#print axioms bach2_of_GRH_of_certificates
#print axioms miller2_of_GRH_of_certificates
#check bach2_of_GRH_of_certificates

end FM06
