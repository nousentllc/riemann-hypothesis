import UnlimitedCutoff

def main (args : List String) : IO UInt32 := do
  match args with
  | ["complete-survey"] =>
    let rows ← IO.FS.readFile "unlimited-complete-inputs.txt"
    for raw in rows.splitOn "\n" do
      if let some n := raw.toNat? then
        IO.println s!"{n},{FM06.LogGap.unlimitedMiller n}"
    return 0
  | _ => pure ()
  return 2
