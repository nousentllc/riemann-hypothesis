import Arithmetic
namespace FM06.C13
open LLS.Check FM06.Dyadic

structure Row where
  b : Nat
  ka : Nat
  kb : Nat
  x : Nat
  kx : Nat

def pcLow (x e : Nat) : Rat :=
  if x < NP then (if x < 705 then 497632/100000 else 498345/100000) else lowerBit e - 2

def witness (r : Row) : BD :=
  let s := Nat.sqrt (r.x * 4^20)
  ⟨r.x, (s : Rat)/(2^20 : Nat), ((s+1 : Nat) : Rat)/(2^20 : Nat),
    lowerBit r.kx, upperBit r.kx, lowerBit r.ka, upperBit r.kb, pcLow r.x r.kx⟩

def bitOK (n e : Nat) : Bool :=
  decide (0 < n) && decide (2^e ≤ n^MP) && decide (n^MP < 2^(e+1))

def valid (a : Nat) (r : Row) : Bool :=
  let d := witness r
  bitOK a r.ka && bitOK r.b r.kb && bitOK r.x r.kx &&
  decide ((2*d.La*d.La).floor.toNat = r.x) && decide (700 ≤ r.x) &&
  decide (0 ≤ d.La) && decide ((r.x : Rat) ≤ 2*d.La*d.La) &&
  sideOK d && decide (0 ≤ K1 d.x d.s1 d.s2 d.l1) &&
  Dyadic.Arithmetic.staticTab d && decide (0 < Dyadic.Arithmetic.marginTab d)

def walk (a stop : Nat) : List Row → Bool
  | [] => decide (a = stop)
  | r::rs => decide (a < 2^100) && decide (r.b = min (2^100) (a + max 1 (a >>> 4))) &&
    valid a r && walk r.b stop rs
end FM06.C13
