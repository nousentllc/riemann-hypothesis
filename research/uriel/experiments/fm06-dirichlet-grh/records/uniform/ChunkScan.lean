import LLSCheck
open LLS.Check

def inventory12 : IO Unit := do
  let mut a := 2^26
  let hi := 2^27
  let mut i := 0
  while a < hi do
    let b := min hi (a + max 1 (a >>> 10))
    let d := mkBD 1024 a b
    IO.println s!"{i},{a},{b},{d.x},{sideOK d},{unifOK d}"
    i := i+1
    a := b
#eval inventory12
