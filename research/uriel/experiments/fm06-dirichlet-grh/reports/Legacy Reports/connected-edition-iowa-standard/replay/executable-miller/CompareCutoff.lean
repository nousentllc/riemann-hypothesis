import AdapterClosure

open FM06.LogInterval

private def optNat : Option Nat → String
  | none => "none"
  | some n => toString n
private def optBool : Option Bool → String
  | none => "none"
  | some b => toString b

def main : IO Unit := do
  for n in [2,3,4,5,7,8,9,15,16,17,31,32,33,127,128,129,255,256,257,561,2047,
            1246274,1834358,3795237,4053633,2^127-1] do
    let k := Nat.log 2 n
    for m in [1,8,16] do
      let e := endpoints n k m
      let c := runCandidate n k m
      IO.println s!"floor,{n},{k},{m},{e.1.num},{e.1.den},{e.2.num},{e.2.den},{optNat c}"
  for n in (List.range 513 ++ [561,1105,1729,2047,3277,4033,65537,1246274,1834358,3795237,4053633,3215031751]) do
    IO.println s!"adapter,{n},{optBool (exactMode n)}"
