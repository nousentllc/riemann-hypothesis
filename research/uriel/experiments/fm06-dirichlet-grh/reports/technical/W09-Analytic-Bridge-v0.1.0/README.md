# W09 — Elementary analytic bridge and open explicit-formula premises

Re-derived the exact seven strict endpoint inequalities with a distinct 12-term atanh enclosure using normalized rational arguments ≤1/3. The small-tail margin at A=22902 remains strictly positive with 1e-9 outward bounds. Verified log(10000001) lies above the first retained middle endpoint and 58 lies below the last endpoint. All rational comparisons pass; [arithmetic receipt](RATIONAL-VERDICT.json). The new formal candidate checks the atanh remainder by Mathlib's `Real.sum_range_sub_log_div_le`, then seven strict endpoint transfers, equality at 3, both angular quadratic upper bounds, middle-cell coverage, and elementary far-tail ratios. No new K until actual terminal gate.

For L≥100 let u=sqrt(L/100)≥1. Since log(u)≤u−1 and log(100)≥2, log L=log 100+2 log u≤u log 100. Consequently log²(L)/L≤log²(100)/100 and log(L)/L≤log(100)/100. From the previously established bound omega(q)/L≤31/100 and LLS Theorem 1.1(1) (under GRH), B(q)≤2 log L+3+0.62 log² L. At L=100 this latter expression divided by L is below 0.26, so the ratio (1+B/L)^2≤1.5876<2/log²3. This yields an elementary comparison without differentiating the ratio. For 58≤L≤100 retain the previously checked 336 directed cells, no unjustified extension. Source: corrected LLS arXiv:1309.3595v3, §1.1, https://arxiv.org/html/1309.3595v3#S1.SS1; source pin of Bach companion c6034d56fbf2985a2c994f228bb8bc710601b0e8.

The two-term angular upper bounds are formally staged from a completed square. The real log bridge and angular bound do not prove the explicit formula, the contour-shift estimates, Hadamard normalizations, Arb zeta/gamma enclosures, LLS theorem or GRH. Previous C-level derivation and N-level middle and tail receipts remain at their original scope. The full finite generation certificate and final proof transport remain open.

## Lean bridge repair

Initial runs 48479971747 and 48480120259 failed, with latest log reporting four noncomputable real-valued definitions and a redundant tactic after norm_num. Source ecbbc9084 marks the definitions noncomputable and removes the discharged tactic. [Repair run 48480556064](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48480556064) submitted; terminal axiom-audited acceptance still required.

## Accepted elementary gate

[KERNEL-RECEIPT.json](KERNEL-RECEIPT.json): repaired run 48480556064 succeeded for all 41 named declarations. This is K for elementary bridges only. Explicit-formula formalization, special-function enclosures, LLS/GRH transport and global composition remain open.
