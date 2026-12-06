/-! Minimal witnesses for traversal-order-dependent serialization.
Each pair below differs only in a binder annotation or a binder name, which
`Expr.eqv` (the `BEq Expr` instance) ignores. -/
namespace ExportOrder

/-- explicit second argument -/
def addExplicit (a b : Nat) : Nat := a + b
/-- implicit second argument; same body up to binder annotation -/
def addImplicit (a : Nat) {b : Nat} : Nat := a + b

/-- binder named `x` -/
theorem reflX : ∀ x : Nat, x = x := fun x => rfl
/-- binder named `y`; alpha-equivalent statement -/
theorem reflY : ∀ y : Nat, y = y := fun y => rfl

/-- instance-implicit vs default on the same type -/
def idInst (α : Type) [inst : Inhabited α] : α := inst.default
def idDefault (α : Type) (inst : Inhabited α) : α := inst.default

end ExportOrder
