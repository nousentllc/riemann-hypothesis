import ReferenceInterface

def main : IO Unit := do
  for line in (← IO.FS.lines "edge-inputs.txt") do
    let (answer,status) := FM06.Reference.render (line.splitOn " ")
    IO.println s!"{line}\t{answer}\t{status}"
