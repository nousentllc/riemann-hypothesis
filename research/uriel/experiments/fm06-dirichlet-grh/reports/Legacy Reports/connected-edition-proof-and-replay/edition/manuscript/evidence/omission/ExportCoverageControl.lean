prelude

namespace FM06.ExportCoverageControl

theorem retain (p : Prop) (hp : p) : p := hp

theorem retainLeft (p q : Prop) (hp : p) (_hq : q) : p := hp

end FM06.ExportCoverageControl
