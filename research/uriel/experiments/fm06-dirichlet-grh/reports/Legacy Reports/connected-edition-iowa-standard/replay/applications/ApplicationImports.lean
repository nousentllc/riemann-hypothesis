import Lean.Environment
import Lean.Util.Path

open Lean

/-- Read the actual direct imports of each local serialized module. External
    libraries are supplied by the pinned toolchain and Mathlib restore. -/
def main (paths : List String) : IO Unit := do
  for p in paths do
    let (data, _) ← readModuleData p
    IO.println (Json.mkObj [("path", toJson p),
      ("imports", toJson (data.imports.map (·.module.toString)))]).compress
