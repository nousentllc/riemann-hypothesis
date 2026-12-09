/-!
Minimal reproduction: binder annotations in exported NDJSON depend on the
order in which alpha-equivalent expressions are first visited.

`addExplicit` and `addImplicit` differ only in the binder info of `b`.
Their types and values are equal under `Expr.eqv` (which ignores binder
names and binder info), so the exporter's `Expr`-keyed caches reuse
whichever serialization was visited first.
-/
def addExplicit (a b : Nat) : Nat := a + b
def addImplicit (a : Nat) {b : Nat} : Nat := a + b
