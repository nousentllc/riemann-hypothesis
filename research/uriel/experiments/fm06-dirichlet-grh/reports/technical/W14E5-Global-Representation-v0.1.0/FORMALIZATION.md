# W14E.5 gate status

Candidate source: [symbols and shape](../../../ci/w14-quadratic-representation/RepresentationSymbols.lean), [recursive representation](../../../ci/w14-quadratic-representation/QuadraticGlobal.lean), [W06 cost integration](../../../ci/w14-quadratic-representation/QuadraticCost.lean), [protocol](../../../ci/w14-quadratic-representation/PROTOCOL.md). No K/R increment before terminal receipts. Scope boundaries in REPORT.md.

## First run — failed shared dependency

[Run 48435248442](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48435248442) source `e698f39038d0e8f2d98f13c53d729703b4a3de7b`. Symbols job 148772206005 reports one error: `signedIntegerMagnitude` negative-constructor case, goal `-1 + -↑a = Int.negSucc a` after simplification. Replace with definitional `rfl` before simplification. Other named readbacks are diagnostic, not accepted. Downstream global and cost depend on the module. Preserve failure and exact targets; no K/R update.

## Next composition source (staged, not yet judged)

[QuadraticIntegration.lean](../../../ci/w14-quadratic-integration/QuadraticIntegration.lean) imports the actual W14E necessary conductor theorem, uses the new signed representation and cost equality, and composes with the actual W14D.2 raw odd checker. It also proves cutoff transfer via the W06 cost equivalence, retaining the independent smaller quadratic cutoff. [Protocol](../../../ci/w14-quadratic-integration/PROTOCOL.md). This file has no execution receipt yet; do not infer acceptance.