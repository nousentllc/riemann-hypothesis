import LLSCheck
open LLS.Check
-- Measured uniform-budget flags on the next original schedule and the proposed split.
def main : IO Unit := do
  let mut a := 2^27
  let hi := 2^100
  while a < hi do
    let b := min hi (a + max 1 (a >>> 4))
    let d := mkBD 1024 a b
    IO.println s!"{a},{b},{d.x},{sideOK d},{unifOK d}"
    a := b
  for (lo,up) in [(134217728,139686483),(134217728,139686484),(139686483,142606336)] do
    let d := mkBD 1024 lo up
    IO.println s!"split,{lo},{up},{d.x},{sideOK d},{unifOK d}"
