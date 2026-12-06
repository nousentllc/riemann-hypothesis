import ReferenceInterface

def main (args : List String) : IO UInt32 := do
  if args != ["boundaries"] then return 2
  let lines ← IO.FS.lines "transition-inputs.txt"
  for s in lines do
    let (answer,status) := FM06.Reference.render ["cutoff",s]
    if status != 0 then throw (IO.userError s!"cutoff {s}: {answer}")
    IO.println s!"{s},{answer}"
  return 0

