import Lake
open Lake DSL
package exportfix
lean_lib Demo
lean_lib PatchedExport
@[default_target] lean_exe «patched-leanexport» where
  root := `PatchedMain
  supportInterpreter := true
lean_exe «ground-truth» where
  root := `tools.GroundTruth
  supportInterpreter := true
lean_exe roundtrip where
  root := `tools.Roundtrip
  supportInterpreter := true
