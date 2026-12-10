# FM-06 Wave A implementation
10 December 2026. User-authorized correction and closure of the immediate review findings. Working branch `experiments/fm06-w07-formal-closure`. The 10M global finite assembly and new 27-cell analytic route remain later phases.

## Scope
Repair the W09 token collisions, isolate the modulo-three lower witness, correct the phase-cost domains, harden the fixed 12-cell evaluator, reconcile accepted results and preserve successful production archives. No monograph promotion or external deposit is included.

## Source and acceptance
The review baseline is `a96e7937bb8ec22c4e63a8d7f2824393c7b9436b`. Repairs and tests have their own commits and live job evidence. An audit-only error introduced in the first Wave A global run used an over-escaped declaration-name expression. Commit `2cf1613e73cce84f9e5c1d3f065ee46922b16f7d` corrects it. The initial run remains part of the failure record.

The uniform-tail run [48500453103](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48500453103) passed 37 roots, all with standard axioms or subsets. [Exact root receipt](UNIFORM-TAIL-KERNEL.json). The LLS theorem and GRH remain external hypotheses.

The [corrected 18-page W09 v0.2.1 draft](../../research-synthesis-v0.2.1-w09/README.md) retains the original twelve-cell frontier and scientific cutoff. Its phase correction is dated 10 December. Phase regressions and the exact output-preserving evaluator are numerical tests.

## Evidence classes
C denotes classical reasoning. N denotes a numerical or bounded arithmetic evaluation. K denotes a terminal Lean build and an explicit audit of named roots. R denotes both stock and independent replay of the same serialized proof bytes. The five categories do not imply external expert replication. Counts include definitions and controls when present. Receipt-based archive custody carries no mathematical acceptance by itself.

## Open work
The production batch theorem joins, explicit OddPremise adapter, finite-to-global wrapper and analytic implication remain open. The alternative 27-cell partition is exploratory and was not substituted into the frozen verifier. The complete 1M dual replay has its own live status. Refer to the top of the [research ledger](../../../RESEARCH-LEDGER.md) for reconciled terminal results.
