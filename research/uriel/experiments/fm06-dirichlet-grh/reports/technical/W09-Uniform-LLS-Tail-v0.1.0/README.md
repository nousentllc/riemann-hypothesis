# W09 — Uniform LLS tail comparison without interval enumeration

<!-- WAVE_A_ROUTING -->
## Terminal repaired acceptance

Run [48503302721](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48503302721), job 149002762409, passed all 37 named roots at 909b32271dc35eab708872578eb6e2b03a5e55af. Spacing the inequality before s.card resolved the parser collision. [Root receipt](../Wave-A-2026-12-10/UNIFORM-TAIL-KERNEL.json). LLS and GRH remain outside the formal arithmetic result. Earlier repair prose below is historical.
<!-- END_WAVE_A_ROUTING -->

Classical exact reduction and separately verified rational arithmetic (C/N). Source: Lamzouri, Li & Soundararajan, corrected arXiv:1309.3595v3, Theorem 1.1(1), https://arxiv.org/html/1309.3595v3#S1.SS1. The theorem assumes GRH and q≥3000. Write L=log q, k=omega(q), S=sum_{p|q} log(p)/(p-1). The published bound is (L+B)^2 where B=max(0,2log L+3+2k(log L)^2/L-2max(0,2log L-8/5-S)).

For L≥58, let T be the first 19 primes (2..67). For a prime p not in T, p≥71. Hence log p≥log71. For p in T, log p≤log71. Summing deficits gives sum_{p|q} log p ≥ sum_{p in T} log p + (k-19)log71. As the left side is ≤L, for k≥20 use the exact lower bounds 57.32 and 4.262 to obtain L≥(58/19)k; at k=20 the strict slack is positive, and the slope 4.262 exceeds 58/19. For k≤19 use L≥58. Thus k/L≤19/58.

The function g(x)=log(x)/(x-1) is decreasing on x>1, from log(b/a)≤b/a−1 and log a≥1−1/a. The constant 0.061 lies between g(71) and g(67), and sum_{p in T}g(p)<3.786. Summing positive deviations on T bounds S≤3.786+0.061(k−19), valid even for k<19. Since max(0,z)≥z, the inner expression in B is at most 31/5+2S−2log L+2k(log L)^2/L. As 4.06<log58<4.061, the constant part after substituting the S bound is ≤3.334. For L≥58, the prior square-root argument gives (log L)^2/L≤(log58)^2/58. Combining these yields the uniform bound
B/L ≤ max(0, 3.334/58+0.122*(19/58)+2*(19/58)*(4.061)^2/58)
=477250699/1682000000 <0.284.
Therefore (L+B)^2 ≤1.284² L² < (2/log²3)L². This is an exact uniform classical result and replaces both the 336-cell arithmetic comparison and the separate far-tail estimate as a sufficient argument, conditional on LLS. The previous results remain preserved.

All required rational log bounds are independently recomputed using 12-term range-reduced atanh and a precise 20-term log2 bound; the attached receipt gives exact outward bounds. The new Lean candidate proves small-prime membership, affine deviation lemma, monotone ratio, count/weighted-sum bounds, full actual primeFactors binding, LLS applicability at log q≥58, and uniform strict comparison. No new K until terminal audit; LLS theorem itself and GRH are not formalized. The explicit-formula middle intervals remain a separate obligation. No priority claim.

## Formal gate submission

Candidate 37 roots, repaired explicit product rewrite at 8465294af464987377fc5d0015a548902fdd1bf3, [run 48486914125](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48486914125). No terminal acceptance yet. Independent Fraction and BigInt comparisons both pass. Neither LLS nor GRH is asserted as proved.

## Repair checkpoint

48486914125 failed on elaboration/tactic errors; all numerical and classical results remain unchanged. Source repair a91baab4dda829fe6d1ef0afb8b91728c8d73bea normalizes the finite-sum conclusion as well as hypotheses, fixes ambiguous coercion, tactic syntax, product cast and zero-conductor contradictions; [48489787658](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48489787658) submitted. No terminal K verdict yet.
