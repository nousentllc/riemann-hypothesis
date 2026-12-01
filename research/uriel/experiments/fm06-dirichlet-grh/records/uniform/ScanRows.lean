import LLSCheck

open LLS.Check

/-- Replay candidate selection with the original side and uniform Booleans, omitting fallback. -/
def scanPinned : IO Unit := do
  let chunks : List (Nat × Nat) := [(3,2^17),(2^17,2^18),(2^18,2^19),
    (2^19,2^20),(2^20,2^21),(2^21,3*2^20),(3*2^20,2^22),
    (2^22,6*2^20),(6*2^20,2^23),(2^23,2^24),(2^24,2^25),
    (2^25,2^26),(2^26,2^27)]
  let mut total := 0
  for ((lo, hi), chunk) in chunks.zipIdx do
    let mut a := lo
    let mut i := 0
    while a < hi do
      let b := min hi (a + max 1 (a >>> 10))
      if a ≥ 2050 then
        total := total+1
        let d := mkBD 1024 a b
        IO.println s!"row {chunk} {i} {a} {b} {d.x} {sideOK d && unifOK d}"
        if sideOK d && unifOK d then
          IO.println s!"first {chunk} {i} {a} {b} {d.x} {total}"
          return
      a := b
      i := i+1
    IO.println s!"completed {chunk} {total}"
  throw (IO.userError "No passing block in the selected schedule.")
#eval scanPinned
