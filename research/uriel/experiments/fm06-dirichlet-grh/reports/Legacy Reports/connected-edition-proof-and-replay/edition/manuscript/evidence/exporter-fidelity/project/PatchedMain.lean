import PatchedExport.Basic
open Lean LeanExport
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (opts, args) := args.partition (fun s => s.startsWith "--" && s.length ≥ 3)
  let (imports, constants) := args.span (· != "--")
  let imports := imports.toArray.map fun mod => { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let constants? := constants.tail?.map fun cs =>
    cs.map fun c => Syntax.decodeNameLit ("`" ++ c) |>.get!
  dumpEnv env constants? opts
