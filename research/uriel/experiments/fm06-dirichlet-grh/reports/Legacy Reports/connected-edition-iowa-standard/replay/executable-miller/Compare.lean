import PythonBase

/-- One row is n,a,guarded model,pinned specification. -/
private def emit (n a : Nat) : IO Unit :=
  IO.println s!"{n},{a},{FM06.SquareLoop.guardedBase n a},{Miller.sppBool n a}"

def main : IO Unit := do
  for k in [1:128] do
    let n := 2*k+1
    for a in [1:n] do emit n a
  for n in [341, 561, 1105, 1729, 2047, 3277, 4033, 65537, 3215031751] do
    for a in [1, 2, 3, 5, 7, 11, n-1] do emit n a
