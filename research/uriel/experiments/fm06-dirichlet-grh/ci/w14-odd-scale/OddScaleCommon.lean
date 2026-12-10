import OddExecution

namespace FM06.OddScale
open FM06.Raw FM06.Fast FM06.OddExecution

structure PackedBlock where
  low : ℕ
  roots : List (ℕ × ℕ)
  labels : List (ℕ × ℕ)
  rows : List (ℕ × List (ℕ × ℕ))
  inverse : List (ℕ × List (ℕ × ℕ))

def lookup {α : Type} (xs : List (ℕ × α)) (i : ℕ) (d : α) : α :=
  ((xs.find? (fun x => x.1 == i)).map Prod.snd).getD d

def decode (b : PackedBlock) : BudgetBlock :=
  ⟨b.low,⟨fun p => lookup b.roots p 0,fun i => lookup b.labels i 0,
    fun i j => lookup (lookup b.rows i []) j 0,
    fun i j => lookup (lookup b.inverse i []) j 0⟩⟩

/-- Local data only. No assumption about lookup completeness or the producer.
All consulted entries are validated by blockBudget. -/
structure ShardData where
  base : ℕ
  factorRows : Array (List (ℕ × ℕ))
  orderTable : List (ℕ × List (ℕ × ℕ))
  certificateRows : Array (List (ℕ × List PackedBlock))

def ShardData.factors (d : ShardData) (n : ℕ) : Factors :=
  let f := d.factorRows[n-d.base]?.getD []
  ⟨f.map Prod.fst,fun p => lookup f p 0⟩

def ShardData.table (d : ShardData) (n : ℕ) : Factors :=
  let f := lookup d.orderTable n []
  ⟨f.map Prod.fst,fun p => lookup f p 0⟩

def ShardData.supply (d : ShardData) (n l : ℕ) : List BudgetBlock :=
  (lookup (d.certificateRows[n-d.base]?.getD []) l []).map decode

#print axioms PackedBlock
#print axioms lookup
#print axioms decode
#print axioms ShardData
#print axioms ShardData.factors
#print axioms ShardData.table
#print axioms ShardData.supply
end FM06.OddScale
