import LLSCheck
open LLS.Check

/-- Numeric readback of the last inequality in the pinned definition of unifOK. -/
def uniformMargin (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 (logHi P0 MP) P0
  let bh := betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0
  Bq d - bh * d.Lb -
    ((primesL.filter (· < P0)).map fun p => pos (wOf d (mkPE p) - bl * (mkPE p).lo)).sum

def emitMargin (a b : Nat) : IO Unit := do
  let v := uniformMargin (mkBD 1024 a b)
  IO.println s!"{a} {v.num} {v.den}"

#eval emitMargin 113459641 113570441
#eval emitMargin 113570441 113681349
