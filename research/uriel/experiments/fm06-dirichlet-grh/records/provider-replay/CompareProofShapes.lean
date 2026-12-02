import Lean.Environment
import Lean.Util.FoldConsts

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

/-- Constructor and head information for the first differing expression node. -/
def shapeTag (e : Expr) : String := match e with
    | .bvar .. => "bvar" | .fvar .. => "fvar" | .mvar .. => "mvar" | .sort .. => "sort"
    | .const .. => "const" | .app .. => "app" | .lam .. => "lambda"
    | .forallE .. => "forall" | .letE .. => "let" | .lit .. => "literal"
    | .mdata .. => "metadata" | .proj .. => "projection"

def summary (e : Expr) : Json :=
  let atom : Option String := match e with
    | .bvar i => some (toString i) | .fvar v => some (toString v.name)
    | .mvar v => some (toString v.name) | .sort u => some (toString u)
    | .const n us => some (toString n ++ " @{" ++ String.intercalate "," (us.map toString) ++ "}")
    | .lam n _ _ _ | .forallE n _ _ _ | .letE n _ _ _ _ => some n.toString
    | .lit v => some (reprStr v) | .proj name i _ => some (name.toString ++ " / " ++ toString i)
    | _ => none
  Json.mkObj [("constructor",toJson (shapeTag e)),("atom",toJson atom),
              ("application_head_constant",toJson (e.getAppFn.constName?.map Name.toString))]

/-- Children in a fixed order. Header differences stay at the parent if every child agrees. -/
def children (e : Expr) : List (String × Expr) := match e with
  | .app f a => [("function",f),("argument",a)]
  | .lam _ t b _ | .forallE _ t b _ => [("domain",t),("body",b)]
  | .letE _ t v b _ => [("type",t),("value",v),("body",b)]
  | .mdata _ e => [("annotated",e)] | .proj _ _ e => [("projected",e)] | _ => []

partial def findDivergence (left right : Expr) (path : Array String) : Json := Id.run do
  if shapeTag left == shapeTag right then
    for ((lk, lv),(rk,rv)) in (children left).zip (children right) do
      if lk == rk && !Expr.eqv lv rv then
        return findDivergence lv rv (path.push lk)
  return Json.mkObj [("path",toJson path),("cached",summary left),("fresh",summary right)]

def divergence (a b : Expr) : Json :=
  if Expr.eqv a b then Json.null else findDivergence a b #[]

def main (args : List String) : IO Unit := do
  let [cached, fresh, name] := args | throw <| IO.userError "expected cached object, rebuilt object, theorem"
  let (_,a) ← readTheorem cached name
  let (_,b) ← readTheorem fresh name
  let refs (v : Expr) := (v.getUsedConstants.map Name.toString).qsortOrd
  let ca := refs a.value
  let fr := refs b.value
  let facts := Json.mkObj [("name",toJson name),("cached_named_constants",toJson ca.size),("fresh_named_constants",toJson fr.size),
    ("cache_only",toJson (ca.filter fun n => !fr.contains n)), ("fresh_only",toJson (fr.filter fun n => !ca.contains n)),
    ("first_non_alpha_divergence",divergence a.value b.value),
    ("self_controls_no_divergence",toJson (divergence a.value a.value == Json.null && divergence b.value b.value == Json.null))]
  IO.println facts.compress
