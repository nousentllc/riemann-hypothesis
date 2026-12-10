# W09 working claim ledger · v0.2.1

The baseline retains its scientific evidence cutoff of 9 December 2026. The phase-domain correction of 10 December includes two additional bounded tests. The correction preserves the finite split at ten million, all twelve middle intervals, the 336 tail comparisons and the previous numerical outputs. It makes no change to the canonical monograph or a public deposit.

| Claim | Scope and status | Supporting material | Remaining limit |
|---|---|---|---|
| W09-C1 | The coefficient must be at least 2/(log 3)². | Proposition 1.1, from the exact two-element group at modulus 3. | Requires a matching upper bound to establish optimality. |
| W09-C2 | A failure of generation yields a primitive prime-order annihilator. Inflation preserves the image. Odd parity forces order two. | Lemma 2.1. | The arithmetic checks do not establish the underlying analytic identities. |
| W09-C3 | The unrestricted supremum dominates the two-phase maximum. The latter bounds the actual exceptional contribution after restriction to the quadratic branch. | Sections 4 and 4.1, equation (4), §8.5 and Proposition 8.1. | The two-phase maximum cannot bound an unrestricted supremum from above in general. |
| W09-N1 | Strict separation for cell 1 at 11 and cell 11 at 23. | checks/check_phase_domains.py and evidence/phase-counterexamples.json, checked at 256 and 384 bits. | Illustrates strictness of the corrected comparison. No assertion of realizable quadratic test angles. |
| W09-N2 | All 12 frozen cells have strictly positive paired lower bounds for both parities. The odd refinement is optional. | Original Arb receipt in reference 13. Independent experimental mpmath interval replay in checks/independent_middle.py. | Same analytic formula. No validation of that formula by numerical agreement alone. |
| W09-N3 | The first seven bands through 22,901 were checked by direct subgroup generation for all 22,899 moduli. | checks/odd_rank_stress.cpp and evidence/odd-rank-stress.json. | Does not cover the eighth band. |
| W09-N4 | Numerical support for the eighth band comes from an earlier all-order computation at cutoff 167. | Historical reference 16, run 48389294892. | No full 10M generation theorem or formal replay is asserted here. |
| W09-N5 | Seven strict endpoint comparisons and 336 elementary tail comparisons pass, with an additional estimate above 100. | checks/check_endpoints.py and evidence/endpoints.json. | External LLS theorem remains conditional on GRH. Historical record locations are only checked as inputs. |
| W09-O1 | Theorem 7.1 is conditional on the listed analytic and certificate premises. | Sections 7, 8 and 11. | External specialist assessment, complete formal integration and author approval remain open. |

The internal arithmetic exercises are reproducibility checks. Repeating an evaluation at two precisions does not establish independent replication. No new Lean or second-kernel result is claimed.
