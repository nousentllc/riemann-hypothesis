import LLSCheck
open LLS.Check
def main : IO Unit := do
  let mut a := 2^25
  let mut old := 0
  let mut i := 0
  while a < 2^26 do
    let b := min (2^26) (a + max 1 (a >>> 10))
    let d := mkBD 1024 a b
    if old != d.x then
      for (p,w) in wList d do IO.println s!"W,{d.x},{p},{w}"
      old := d.x
    IO.println s!"R,{i},{a},{b},{d.x},{(Bq d * (SC : Rat)).floor.toNat},{sideOK d},{unifOK d}"
    a := b
    i := i + 1
