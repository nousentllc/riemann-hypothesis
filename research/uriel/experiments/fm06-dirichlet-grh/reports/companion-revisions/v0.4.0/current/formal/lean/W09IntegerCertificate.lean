import W09IntegerCertificate.Cell01
import W09IntegerCertificate.Cell02
import W09IntegerCertificate.Cell03
import W09IntegerCertificate.Cell04
import W09IntegerCertificate.Cell05
import W09IntegerCertificate.Cell06
import W09IntegerCertificate.Cell07
import W09IntegerCertificate.Cell08
import W09IntegerCertificate.Cell09
import W09IntegerCertificate.Cell10
import W09IntegerCertificate.Cell11
import W09IntegerCertificate.Cell12

namespace FM06.W09.IntegerCertificate

/-- All twelve exact integer gates. The analytic interpretation is not asserted. -/
theorem allCellsValid :
  Valid cell01 ∧
  Valid cell02 ∧
  Valid cell03 ∧
  Valid cell04 ∧
  Valid cell05 ∧
  Valid cell06 ∧
  Valid cell07 ∧
  Valid cell08 ∧
  Valid cell09 ∧
  Valid cell10 ∧
  Valid cell11 ∧
  Valid cell12 :=
  ⟨cell01Valid, cell02Valid, cell03Valid, cell04Valid, cell05Valid, cell06Valid, cell07Valid, cell08Valid, cell09Valid, cell10Valid, cell11Valid, cell12Valid⟩

#print axioms allCellsValid

end FM06.W09.IntegerCertificate
