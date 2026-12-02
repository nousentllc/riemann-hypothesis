import Lean.Environment

open Lean

/-- Read the complete stored theorem in the region carrying its proof. -/
def readTheorem (path name : String) : IO (Nat × TheoremVal) := do
  let paths := #[path, path ++ ".server", path ++ ".private"]
  let parts ← readModuleDataParts (paths.map System.FilePath.mk)
  let mut found := #[]
  for h : i in [:parts.size] do
    for c in parts[i].1.constants do
      if let .thmInfo v := c then
        if v.name.toString == name then
          found := found.push (i,v)
  let #[(i,v)] := found | throw <| IO.userError s!"Expected one stored theorem proof for {name}, found {found.size}"
  return (i,v)

def main (args : List String) : IO Unit := do
  let [cached, fresh, name] := args | throw <| IO.userError "expected cached object, rebuilt object, theorem"
  let (i,a) ← readTheorem cached name
  let (j,b) ← readTheorem fresh name
  -- Lean.Expr.equal includes binder names and annotations. Ordinary BEq Expr
  -- checks alpha equivalence, which is a weaker comparison.
  let facts := Json.mkObj [("name", toJson name), ("cached_region", toJson i), ("fresh_region", toJson j),
    ("same_name", toJson (a.name == b.name)), ("same_universe_parameters", toJson (a.levelParams == b.levelParams)),
    ("type_equal", toJson (Expr.equal a.type b.type)), ("proof_equal", toJson (Expr.equal a.value b.value)),
    ("type_alpha_equivalent", toJson (Expr.eqv a.type b.type)), ("proof_alpha_equivalent", toJson (Expr.eqv a.value b.value)),
    ("type_equals_other_proof_control", toJson (Expr.equal a.type b.value))]
  IO.println facts.compress
