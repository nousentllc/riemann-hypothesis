import LLSCheck
open LLS.Check
def observe (a b : Nat) : IO Unit := do
  let d := mkBD 1024 a b
  let ps := primesL.filter (· ≤ d.x)
  let bn := (Bq d * (SC : Rat)).floor.toNat
  IO.println s!"range {a} {b}"
  IO.println s!"x {d.x}"
  for (key,r) in [("s1",d.s1),("s2",d.s2),("l1",d.l1),("l2",d.l2),("La",d.La),("Lb",d.Lb),("Pc",d.Pc)] do
    IO.println s!"{key} {r.num} {r.den}"
  IO.println s!"ps {ps}"
  IO.println s!"weights {(wList d).map Prod.snd}"
  IO.println s!"bn {bn}"
  for q in [a:b] do
    IO.println s!"sum {q} {sumDiv q (wList d) 0}"
  IO.println s!"branches {sideOK d} {unifOK d} {wListOK d} {blockOK 1024 a b}"
#eval observe 2048 2050
