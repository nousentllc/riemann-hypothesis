import UnlimitedCutoff

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cutoff", raw] =>
    if let some n := raw.toNat? then
      IO.println (FM06.LogGap.unlimitedCutoff n)
      return 0
  | ["primality", raw] =>
    if let some n := raw.toNat? then
      IO.println (FM06.LogGap.unlimitedMiller n)
      return 0
  | ["survey"] =>
    let rows ← IO.FS.readFile "transition-inputs.txt"
    for raw in rows.splitOn "\n" do
      if let some n := raw.toNat? then
        if h : 2 ≤ n then
          let j := FM06.LogGap.firstPrecision n h
          IO.println s!"{n},{8*2^j},{FM06.LogGap.unlimitedCutoff n}"
    return 0
  | _ => pure ()
  return 2
