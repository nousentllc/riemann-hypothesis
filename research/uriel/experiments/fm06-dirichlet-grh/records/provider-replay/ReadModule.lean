import Lean.Environment
import Lean.Util.FoldConsts

open Lean

/-- Inspect stored declarations without importing their dependencies or accepting their proofs. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected one module object"
  let mut files := #[System.FilePath.mk path]
  if ← (System.FilePath.mk (path ++ ".private")).pathExists then
    files := files ++ #[System.FilePath.mk (path ++ ".server"), System.FilePath.mk (path ++ ".private")]
  let parts ← readModuleDataParts files
  for h : i in [:parts.size] do
    for c in parts[i].1.constants do
      let (kind, body) : String × Option Expr := match c with
        | .thmInfo v => ("theorem", some v.value)
        | .defnInfo v => ("definition", some v.value)
        | .opaqueInfo v => ("opaque", some v.value)
        | .axiomInfo _ => ("axiom", none)
        | _ => ("other", none)
      let refs := fun (v : Expr) => (v.getUsedConstants.map Name.toString).qsortOrd
      let row := Json.mkObj [("part", toJson i), ("name", toJson c.name.toString),
        ("kind", toJson kind), ("type_refs", toJson (refs c.type)), ("value_refs", toJson (body.map refs))]
      IO.println row.compress
