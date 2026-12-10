# Formalization checkpoint

[QuadraticFast.lean](../../../ci/w14-budget-refinement/QuadraticFast.lean) · [OddBudget.lean](../../../ci/w14-budget-refinement/OddBudget.lean) · [protocol](../../../ci/w14-budget-refinement/PROTOCOL.md). These are newly submitted candidates, not accepted K roots. The selected-label theorem is adapted from the exact accepted Interpretation.lean proof (the coordinate construction and inverse rows are unchanged; final set of units is restricted to the actual selected labels). Preserve terminal gate receipts separately. All-band computational acceptance and full conductor order routing are explicit outstanding gates.

## First formal gate

[Run 48453369324](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48453369324), source `617a001fc73f449af243546a28a30f0ebb544197`. Odd job 148834953505 passed all seven roots ([exact receipt](ODD-KERNEL-RECEIPT.json)); new audited total 425, R 175. Quadratic job 148834953015 failed on two Boolean elimination elaborations and disclosed the transitive choice dependency of minSqFac on the executable path. Replace it with a structural square-divisor loop and equivalence proof; do not relax the no-choice gate. Earlier failed logs are preserved. Concrete finite execution still open.

## Repaired gate — accepted

[Run 48454061207](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48454061207), source `bebf3c9ddabba6df4bbac546bf9647141f3e3d67`. Both jobs terminal success. Quadratic job 148837345404 passes all twenty named declarations and no-choice executable dependency checks ([receipt](QUADRATIC-KERNEL-RECEIPT.json)); the odd job repeats its already counted seven. Total 445 audited declarations, 175 distinct independently replayed roots. No concrete complete finite evaluation. Next: bind raw rank certificate data to selected-label budget theorem, prove order routing from conductor necessity, validate all shards, then compose and independently replay. In particular, the abstract coveredShardsEmpty theorem requires actual coverage by passing shard checks.
