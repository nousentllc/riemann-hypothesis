import Lake.Check.Compare
import Lean

/-! Run Lean 4.36.0's actual statement comparator on the Mathlib challenge and a record projection.
The second argument is a statement comparison view. It deliberately does not supply proof-only
dependencies for a separate kernel replay. Those have a distinct full-stream checker receipt. -/
private def primitives : Array Lean.Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
    ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
    ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

def main (args : List String) : IO UInt32 := do
  let [challengeName, solutionName, namespaceName] := args | return 2
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengeName .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionName .read)
  let roots := #[(namespaceName ++ ".bach").toName,(namespaceName ++ ".miller").toName]
  let axioms := #[``propext,``Quot.sound,``Classical.choice]
  let absent := primitives.filter fun n => !solution.constMap.contains n
  let present := primitives.filter fun n => solution.constMap.contains n
  IO.println s!"Primitive targets absent from solution: {absent}"
  match Lake.Check.compareAt challenge solution (roots ++ axioms) #[] present with
  | .error reason => IO.eprintln reason; return 1
  | .ok () =>
    IO.println s!"Lake.Check.compareAt accepted both named theorem statements, three axiom types, and {present.size} archived primitive targets."
    return 0
