import Lean.Elab.ParseImportsFast

open Lean

/-- Read one JSON pair of path and complete source per line. Use Lake's pinned header parser. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let input ← IO.ofExcept (Json.parse line >>= fromJson? (α := String × String))
    let header ← Lean.parseImports' input.2 input.1
    let names := header.imports.map fun i => i.module.toString
    stdout.putStrLn (toJson (input.1, names)).compress
