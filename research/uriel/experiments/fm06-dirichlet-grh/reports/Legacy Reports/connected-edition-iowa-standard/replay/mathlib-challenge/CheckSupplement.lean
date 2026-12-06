import Lake.Check.Compare
import Lean

/-! Join declarations from Lean's own primitive export into the statement view only.
    Every overlap must have identical ConstantInfo. Neither theorem can be supplied here. -/
private def readEnv (path : String) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk path .read)

def main (args : List String) : IO UInt32 := do
  let challengePath :: viewPath :: supplementPath :: primitiveArgs := args | return 2
  let roots := #["FM06.ProviderReplay.bach".toName, "FM06.ProviderReplay.miller".toName]
  let axioms := #[``propext, ``Quot.sound, ``Classical.choice]
  let challenge ← readEnv challengePath
  let mut view ← readEnv viewPath
  let supplement ← readEnv supplementPath
  let mut overlaps := 0
  let mut added := #[]
  for n in supplement.constOrder do
    if roots.contains n then throw <| IO.userError s!"Unexpected research declaration {n}"
    let some d := supplement.constMap[n]? | return 2
    if let some old := view.constMap[n]? then
      if old != d then throw <| IO.userError s!"Inconsistent overlap at {n}"
      overlaps := overlaps + 1
    else
      view := {constMap := view.constMap.insert n d, constOrder := view.constOrder.push n}
      added := added.push n
  IO.println s!"Equal overlaps {overlaps}; added {added.size}: {added}"
  let primitives := primitiveArgs.toArray.map String.toName
  if primitives.size != 26 then return 2
  match Lake.Check.compareAt challenge view (roots ++ axioms) #[] primitives with
  | .error reason => IO.eprintln reason; return 1
  | .ok () =>
    IO.println "Lake.Check.compareAt accepted both closed statements, the three axiom types and all 26 primitives in the supplemented environment."
    return 0
