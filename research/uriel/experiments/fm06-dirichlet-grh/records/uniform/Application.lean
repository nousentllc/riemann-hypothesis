import FullChunk
import CertificateInterfaceLocal
import LLS.Bach2.Main2
namespace W03Uniform.Application
open Erdos985
def fieldCertificates : FM06.FiniteCertificates where
  c0 := LLS.chunk2_ok_0
  c1 := LLS.chunk2_ok_1
  c2 := LLS.chunk2_ok_2
  c3 := LLS.chunk2_ok_3
  c4 := LLS.chunk2_ok_4
  c5 := LLS.chunk2_ok_5
  c6 := LLS.chunk2_ok_6
  c7 := LLS.chunk2_ok_7
  c8 := LLS.chunk2_ok_8
  c9 := LLS.chunk2_ok_9
  c10 := LLS.chunk2_ok_10
  c11 := LLS.chunk2_ok_11
  c12 := W03Uniform.Chunk12.chunk12_ok
  c13 := LLS.chunk2_ok_13
  c14 := LLS.chunk2_ok_14
theorem bach (h : DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2 :=
  FM06.bach2_of_GRH_of_certificates h fieldCertificates
theorem miller (h : DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2 :=
  FM06.miller2_of_GRH_of_certificates h fieldCertificates
#check bach
#check miller
#print axioms LLS.bach2_of_GRH
#print axioms LLS.miller2_of_GRH
#print axioms bach
#print axioms miller
end W03Uniform.Application
