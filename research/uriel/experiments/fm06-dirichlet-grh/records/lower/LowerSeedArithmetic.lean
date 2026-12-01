import LowerNumeric
namespace FM06.SeedNumeric
open Ankeny.Checker
def allowedOK (q x : Nat) (ps : List Nat) : Bool :=
  ps.all (fun p => decide (p ∈ W03Uniform.Tables.primes) &&
    decide (p≤x) && decide (Nat.gcd p q=1))

def valid (q m n : Nat) (allowed : List Nat) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => w.all (fun p => decide (p ∈ allowed)) &&
    decide (Nat.gcd w.prod q=1) && decide (w.prod % m = 1 % m)) &&
  reachesAll n (ws.map fun w => w.prod % n)
end FM06.SeedNumeric
