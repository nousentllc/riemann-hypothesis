import AdapterClosure

namespace FM06.Reference

def base (n a : Nat) : Option Bool :=
  if n < 3 || n % 2 == 0 || a < 1 || n ≤ a then none
  else some (FM06.SquareLoop.guardedBase n a)

def cutoff (n : Nat) : Option (Nat × Nat) := Id.run do
  if n < 2 then return none
  for m in FM06.LogInterval.defaultTerms do
    if let some value := FM06.LogInterval.runCandidate n (Nat.log 2 n) m then return some (m,value)
  return none

def render (args : List String) : String × UInt32 :=
  match args with
  | ["base", ns, as_] =>
    match ns.toNat?, as_.toNat? with
    | some n, some a =>
      match base n a with
      | some true => ("passes-base",0)
      | some false => ("compositeness-witness",0)
      | none => ("invalid-input",2)
    | _,_ => ("invalid-input",2)
  | ["exact", ns] =>
    match ns.toNat? with
    | some n =>
      match FM06.LogInterval.exactMode n with
      | some true => ("prime-under-Bach",0)
      | some false => ("not-prime",0)
      | none => ("unresolved-precision",3)
    | none => ("invalid-input",2)
  | ["cutoff", ns] =>
    match ns.toNat? with
    | some n =>
      if n < 2 then ("invalid-input",2)
      else match cutoff n with
      | some (m,b) => (s!"{m},{b}",0)
      | none => ("unresolved-precision",3)
    | none => ("invalid-input",2)
  | _ => ("usage: base n a | exact n | cutoff n",2)

end FM06.Reference

