# W06 repair 1

Original failed run: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48247492745 . The pinned Lean installation and Mathlib cache succeeded. The log reports the prime-order annihilator theorem with the three standard axioms, but PrimeOrder as a module failed at `Subgroup.closure_le.mpr`; the next declaration was printed with `sorryAx` after elaboration error. No accepted module or five-root audit resulted.

The pinned Mathlib source at 56a005855ea17e0b0958f73ec801ae140b0a1679 declares `closure_le (K := K)` with the subgroup argument. The repair applies that argument explicitly in the disposable materialized project. The original checkpoint, source manifest, and W04 run are unchanged. The new proof body and its digest are recorded, and the existing build and transitive-axiom gate must still pass. This is not a mathematical change or a successful kernel verdict.
