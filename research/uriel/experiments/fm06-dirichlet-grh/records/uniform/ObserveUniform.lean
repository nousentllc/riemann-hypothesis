import LLSCheck
open LLS.Check

def inspectBlock (m a b : Nat) : IO Unit := do
  let d := mkBD m a b
  IO.println s!"range {a} {b}"
  IO.println s!"x {d.x}"
  for (key,r) in [("s1",d.s1),("s2",d.s2),("l1",d.l1),("l2",d.l2),("La",d.La),("Lb",d.Lb),("Pc",d.Pc)] do
    IO.println s!"{key} {r.num} {r.den}"
  IO.println s!"small {primesL.filter (· < P0)}"
  IO.println s!"branches {sideOK d} {unifOK d}"
  if unifOK d then IO.println s!"block {blockOK m a b}"

#eval inspectBlock 1024 113459641 113570441
#eval inspectBlock 1024 113570441 113681349
