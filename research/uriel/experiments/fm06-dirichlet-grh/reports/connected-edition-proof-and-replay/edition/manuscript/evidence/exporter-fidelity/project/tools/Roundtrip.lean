import Lean
import LeanExport.Parse
open Lean
/-! Round-trip fidelity check using Lean's own export parser (`LeanExport.parseStream`).
For each root, compare the parsed type and value with the live environment using
`Expr.eqv` (what the kernel and Lake's comparator use) and `Expr.equal`
(structural: binder names and binder annotations included).
Usage: roundtrip MODULE EXPORT.ndjson [NAME...]  (no names: every constant in the export).
Prints one line per field that is not structurally equal, then a summary; exit 1 if any. -/
/-- Apply the exporter's documented normalizations (default flags): drop `mdata`, set `let` `nonDep := false`.
Structural comparison is made against this normal form, so only unintended changes are reported. -/
partial def normalize : Expr → Expr
  | .mdata _ e => normalize e
  | .app f a => .app (normalize f) (normalize a)
  | .lam n d b bi => .lam n (normalize d) (normalize b) bi
  | .forallE n d b bi => .forallE n (normalize d) (normalize b) bi
  | .letE n d v b _ => .letE n (normalize d) (normalize v) (normalize b) false
  | .proj s i e => .proj s i (normalize e)
  | e => e

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mod :: file :: roots := args | throw (IO.userError "usage: roundtrip MODULE EXPORT [NAME...]")
  let env ← importModules #[{ module := mod.toName }] {}
  let h ← IO.FS.Handle.mk file .read
  let exp ← LeanExport.parseStream (IO.FS.Stream.ofHandle h)
  let mut bad := false
  let mut nDecl := 0
  let mut nField := 0
  let mut nBad := 0
  let mut badDecls : Std.HashSet Name := {}
  let names : List Name := if roots.isEmpty then exp.constMap.toList.map (·.1) else roots.map (·.toName)
  for n in names do
    let c := n.toString
    nDecl := nDecl + 1
    let some orig := env.find? n | throw (IO.userError s!"missing {c}")
    let some got := exp.constMap[n]? | throw (IO.userError s!"not in export {c}")
    let mut fields := #[("type", normalize orig.type, got.type)]
    if let (some v, some w) := (orig.value? (allowOpaque := true), got.value? (allowOpaque := true)) then
      fields := fields.push ("value", normalize v, w)
    for (f, a, b) in fields do
      nField := nField + 1
      let eqv := a.eqv b
      let eq := a.equal b
      if !eq then
        bad := true; nBad := nBad + 1; badDecls := badDecls.insert n
      if !roots.isEmpty || !eq then
        IO.println s!"{c}\t{f}\teqv={eqv}\tequal={eq}"
  IO.println s!"SUMMARY\tdeclarations={nDecl}\tfields={nField}\tstructurally_different_fields={nBad}\tdeclarations_affected={badDecls.size}"
  return (if bad then 1 else 0)
