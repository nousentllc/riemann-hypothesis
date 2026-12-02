import Statements
import Erdos985.Statement

namespace FM06.ProviderPremise

/-- Equality by reduction between the two independently named propositions. -/
theorem same : _root_.DirichletLNonvanishingRightOfHalf =
    Erdos985.DirichletLNonvanishingRightOfHalf := rfl

/-- Any proof of the provider proposition can be used directly by the conditional consumer. -/
theorem transport (h : _root_.DirichletLNonvanishingRightOfHalf) :
    Erdos985.DirichletLNonvanishingRightOfHalf := h

#check same
#check transport
#print axioms same
#print axioms transport

end FM06.ProviderPremise
