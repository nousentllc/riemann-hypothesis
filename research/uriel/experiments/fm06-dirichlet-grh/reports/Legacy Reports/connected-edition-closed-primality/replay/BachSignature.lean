import Ankeny.Statement

/- Local interface fixture for emitting the application. Its axiom must never occur
   in the final linked stream. The source-build entry point imports the genuine
   DischargedApplications module instead. -/
namespace FM06.ProviderReplay
axiom bach : Ankeny.BachSubgroupBound 2
end FM06.ProviderReplay
