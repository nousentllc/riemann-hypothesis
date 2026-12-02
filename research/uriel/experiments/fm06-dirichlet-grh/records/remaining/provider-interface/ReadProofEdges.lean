import Lean.Environment
import Lean.Util.FoldConsts

open Lean

/-- Inspect stored constant references in one module without elaborating or checking its imports. -/
def main (args : List String) : IO Unit := do
  let path :: target :: [] := args | throw <| IO.userError "expected MODULE.olean DECLARATION"
  let file : System.FilePath := path
  let mut files := #[file]
  if ← (System.FilePath.mk (path ++ ".private")).pathExists then
    files := files ++ #[System.FilePath.mk (path ++ ".server"), System.FilePath.mk (path ++ ".private")]
  let parts ← readModuleDataParts files
  let sorted := fun (e : Expr) => (e.getUsedConstants.map Name.toString).qsortOrd
  let mut found := false
  for h : i in [:parts.size] do
    let data := parts[i].1
    for c in data.constants do
      if c.name.toString == target then
        let body := match c with
          | .thmInfo t => some t.value
          | _ => none
        found := found || body.isSome
        let row := Json.mkObj [("part",toJson i),("target",toJson target),
          ("theorem_body",toJson body.isSome),("type_constants",toJson (sorted c.type)),
          ("proof_constants",toJson (body.map sorted))]
        IO.println row.compress
  if !found then throw <| IO.userError "the requested stored theorem body was absent"
