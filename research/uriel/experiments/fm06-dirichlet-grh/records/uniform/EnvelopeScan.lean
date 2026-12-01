import LLSCheck
open LLS.Check

/-- Diagnostic for a sufficient divisor bound. Each row still needs a proof for formal replay. -/
def envelopeRows : IO Unit := do
  let mut a := 2^26
  let hi := 2^27
  let mut i := 0
  while a < hi do
    let b := min hi (a + max 1 (a >>> 10))
    let d := mkBD 1024 a b
    let bn := (Bq d * (SC : Rat)).floor.toNat
    let ws := ((wList d).map Prod.snd).mergeSort (· ≥ ·)
    let top := (ws.take 8).sum
    IO.println s!"{i},{a},{b},{d.x},{top},{bn},{wListOK d},{decide ((bn : Rat)/(SC : Rat) ≤ Bq d)}"
    a := b
    i := i+1
#eval envelopeRows
