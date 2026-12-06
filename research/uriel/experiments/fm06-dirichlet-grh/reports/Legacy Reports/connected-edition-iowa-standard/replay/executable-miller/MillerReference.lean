import ReferenceInterface

def main (args : List String) : IO UInt32 := do
  let (message,status) := FM06.Reference.render args
  IO.println message
  return status
