import LLSCheck
open LLS.Check
-- Executable observation only. This file supplies no proof to Cover.
def main : IO Unit := do
  for i in [100:2500] do
    let a := 2^i
    let b := 2^(i+1)
    let d := mkBD 64 a b
    IO.println s!"{i},{d.x},{sideOK d},{unifOK d},{blockOK 64 a b}"
