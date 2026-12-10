# Local and hosted replication results

10 December 2026. Protocol frozen at 09:25 UTC before this new local replay. The earlier exploratory outputs were already known. The reproduction results below are numerical evidence; the separately identified hosted endpoint section records elementary Lean kernel acceptance.

A label clarification after the initial replay expands odd to odd parity throughout new output fields and documentation. All input cells, numerical formulas, precision levels, thresholds, and comparator rules remain fixed. The initial protocol, code and outputs are preserved under history/initial-labels. A fresh replay verifies the clarified packet.

A second prelaunch amendment at 09:30:39 UTC adds explicit whitespace around comparisons and type annotations in the new endpoint Lean module. Its nonwhitespace source is identical. The pinned W09Elementary source is unchanged. The earlier parity-amended protocol and result are retained under history/parity-labels. The full post-formatting replay passed, with every numerical output byte-identical to that prior replay.

## Outcome

All 27 paired estimates passed in the directed-integer implementation and the direct Arb formulation at both 256 and 384 bits. The original twelve-cell verdict reproduced exactly. The fifteen added cells and all historical exploratory numerators also reproduced. The two Arb precision levels agree on their rounded lower numerators within the fixed unit tolerance.

| Minimum over all 27 cells | Directed integers | Arb |
| --- | ---: | ---: |
| Paired bound, even parity | 9.592904137645 | 9.606549635753 |
| Paired bound, odd parity | 0.401056034581 | 0.415630167430 |
| 2F, even parity | 6.710501370277 | 6.724146868385 |
| Q2, odd parity and prime order, hence quadratic | 1.190533511066 | 1.205107643916 |

The coarse odd-parity 2F comparator is nonpositive on all fifteen added cells in both implementations. Four of the original twelve cells also have nonpositive coarse odd-parity bounds at the fixed directed series depth, while Arb resolves those original values positively. The primary paired estimates remain positive in every case. All comparator outputs are retained in local-results.

The exact-rational checks confirm all 27 strict floors and primorial counts. At the new left endpoint, the cutoff quantity lies strictly between 167.001127525805 and 167.001127525806. The lower logarithm bound at 22,902 exceeds 10.03897. The final upper endpoint exceeds 58. The unchanged twelve input rows form the final twelve rows of this table, so the cell boundary at 16.11809565095832 agrees exactly.

Both unrestricted-phase counterexamples reproduced at extended-table rows 16 and 26. All 25 malformed or altered inputs were rejected for the expected reason. Direct subgroup enumeration again gave G(30,030) = 31, with 29 generating 2,880 of the 5,760 units and 31 completing the group.

The first hosted numerical job passed. The endpoint Lean job compiled all 30 declarations and printed standard axioms, then its auditor rejected an unused-variable linter warning. This exposed an overbroad warning gate introduced by the study. The repair retains the unused hypothesis under the binder _hL and records informational linter warnings while continuing to reject errors, admitted proofs, missing or duplicated targets, and custom axioms. Thirteen auditor regression cases passed under both ordinary and optimized Python. The full numerical replay after the repair passed with byte-identical numerical outputs. The corrected hosted run [48516702825](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48516702825) subsequently passed both the numerical and kernel jobs at source `b915a5bdef1d00e1379867323b5aa511c550226c`. Stock Lean accepted all 30 elementary endpoint and coverage declarations with only `propext`, `Classical.choice` and `Quot.sound`. The [hosted acceptance receipt](hosted-accepted-48516702825/HOSTED-ACCEPTANCE.json) records the two jobs, exact artifact digests and source protocol; the [readback record](hosted-accepted-48516702825/READBACK-VERIFICATION.json) verifies both original ZIPs, their CRCs and all 16 endpoint plus 9 numerical manifest entries. This closes the preparatory numerical and elementary endpoint gates. The analytic exclusion implications and the new global composition remain open. The failed attempt and its original artifact identities are preserved under history/failed-hosted-48515633126.

## Interpretation

The parity columns use chi(-1) = +1 for even parity and -1 for odd parity. A character of odd prime order has even parity and uses the unrestricted paired or 2F estimate. Q2 is confined to actual quadratic characters in the odd-parity branch.

The fixed-table numerical evidence supports investigating the lower analytic frontier of 22,902. It supports both the unrestricted paired method and a parity-dependent method using 2F and Q2. The latter still needs the order-two reduction in the odd-parity branch. Numerical agreement leaves the analytic explicit formula, primitive descent, conductor saving, and universal character quantifiers to be established mathematically. The seven-band finite wrapper and the new 27-cell global interface also remain separate proof obligations.

The source protocol, exact output manifest, backend versions, all cell margins, rational endpoint checks, controls, and modulo-30,030 calculation are included under local-results. The corrected W09 v0.2.1 paper keeps its original twelve-cell architecture.
