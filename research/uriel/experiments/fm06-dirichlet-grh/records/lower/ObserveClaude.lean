import LLSCheck
open LLS.Check

def main : IO Unit := do
  let r := List.range' 3 284
  IO.println s!"rows x < 64: {(r.filter (fun q => (mkBD 1024 q (q+1)).x < 64)).length}"
  IO.println s!"one more unit of fuel: {go 1024 10 287 285 3}"
  IO.println s!"exact row count as fuel: {go 1024 10 287 284 3}"
  IO.println s!"clipped checker: {checkChunk 1024 10 3 287}"
