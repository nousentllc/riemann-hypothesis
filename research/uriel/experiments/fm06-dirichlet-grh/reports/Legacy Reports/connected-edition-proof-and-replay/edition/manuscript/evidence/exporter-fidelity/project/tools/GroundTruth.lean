import Lean
open Lean
/-- Canonical rendering with binder names and binder annotations (matches tools/decode.py). -/
def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

partial def render : Expr → String
  | .bvar i => s!"#{i}"
  | .sort _ => "Sort"
  | .const n _ => s!"`{n.toString (escape := false)}"
  | .app f a => s!"({render f} {render a})"
  | .lam n d b bi => s!"(fun {n.toString (escape := false)}:{biStr bi} {render d} => {render b})"
  | .forallE n d b bi => s!"(forall {n.toString (escape := false)}:{biStr bi} {render d}, {render b})"
  | .letE n d v b _ => s!"(let {n.toString (escape := false)} {render d} := {render v}; {render b})"
  | .lit (.natVal k) => s!"{k}"
  | .lit (.strVal s) => s!"\"{s}\""
  | .mdata _ e => render e
  | .proj s i e => s!"({render e}.{s}.{i})"
  | _ => "?"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Demo }] {}
  for c in args do
    let n := c.toName
    let some ci := env.find? n | throw (IO.userError s!"missing {c}")
    IO.println s!"{c}\ttype\t{render ci.type}"
    if let some v := ci.value? (allowOpaque := true) then IO.println s!"{c}\tvalue\t{render v}"
