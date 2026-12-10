# W14E.6 / W14D.4 — cost-first quadratic filtering and disjoint rank budgets

Justin Candler / Nous Enterprises LLC · 9 December 2026 · C/N checkpoint. Base 547e6441149916eb0b6d8cc07d62d473a620590b. New design and complete bounded arithmetic execution, not a new kernel theorem. This is a sufficient finite-domain route for W09 and an engineering contribution to W14, separate from the 100B record frontier.

## 1. Mathematical reduction

Let f be a primitive character conductor, l its exact odd prime order, and y the chosen generation cutoff. W07 proves the necessary conductor shape: each factor is a tame prime q with l|q−1 appearing once, or the unique wild square l². No prime 2 divides f. For fixed f, the quotient U(f)/U(f)^l has one scalar F_l coordinate for each conductor prime factor. W12 identifies the tame coordinate through the l-th-root subgroup modulo q and the wild coordinate through the Fermat quotient modulo l². A nontrivial order-l character defines a nonzero linear functional on this quotient; every row associated with a prime p≤y coprime to f is an eligible unit.

Let S_1,...,S_t be pairwise disjoint sets of eligible primes, each with evaluation rows spanning the entire quotient. For every nontrivial order-l character, every S_i contains at least one p with χ(p)≠1. As these are units, χ(p)≠0. Therefore each such p belongs to the actual W06 suppression set. Distinctness across sets gives

  C_y(χ) = f * product_{p suppressed} p >= f * product_i min(S_i).

If the last quantity exceeds B, no such cost divides any positive n≤B. This is a sufficient bound on every order-l character at f, even imprimitive ones, which is stronger than needed. Pairwise disjoint prime labels, full span of each set, actual conductor and cutoff are essential; merely counting full-rank sets is invalid. The proof can reuse W12 inverseRowsSpan and rankCriterion; the current full checker must be generalized from all eligible primes to the chosen labels. It then composes with fails_iff_primitiveCost and the accepted W14E.5 quadratic branch. The abstract proof is classical; its formal implementation and complete arithmetic acceptance are separate gates.

## 2. Exhaustive conductor-domain route

For odd f≥3, factor using an SPF sieve. Reject cubes, multiple squares, or an even conductor. If there is a square q², l=q is the sole possible order and must divide each other prime minus one. If squarefree, all possible l are exactly the odd prime divisors of gcd_{q|f}(q−1). This follows from W07 necessity; no primitive character can be omitted. The algorithm enumerates every such pair up to each B. For each pair, choose eligible primes in descending order, greedily insert linearly independent rows, close a basis when rank equals dimension, and remove only the used labels. Repeat until the certified lower budget exceeds B or no next basis can be obtained. Failure of this sufficient procedure is inconclusive, never a proof of an obstruction. Verify each selected square matrix by an independent determinant calculation, distinct labels, eligibility, and exact integer product. In rank one, the nonidentity of the local power image suffices to certify a nonzero row; the normalized 0/1 indicator is used only for this dimension-one test, not as a fixed scalar coordinate for higher-dimensional matrices.

At f=91,l=3, the selected bases are [[167,163],[157,149],[151,139]], giving lower cost 307206263 > 10M. This does not assert that this lower bound is the true minimum cost.

## 3. Quadratic cost-first refinement

The accepted signed-wheel completeness and actual character representation allow the exact prefix cost to restrict magnitude before testing shape. Compute the suppression product with early exit as soon as c>B. On a surviving cost use A≤floor(B/c)c for the interval condition; only then test fundamental discriminant shape and squarefreeness. The order of these conjuncts does not change acceptance. A direct signed scan uses Euler-power symbol tables and SPF squarefree recurrence; the wheel uses square enumeration symbol tables and a separate trial-square divisor test, with the shared prime sieve and arithmetic domain explicitly acknowledged. Both routes check complete survivor tuples. Costs and modular arithmetic are exact integers within the safe JS integer domain: all modular products are below 10^14, products across basis minima stop after first exceeding B, and the rank>1 modulus is bounded by the product of at least two eligible conductor factors. Rank-one modular powers need no log search.

| A | B | quadratic y | signed wheel visits | post-cost/interval shape candidates | survivors | odd y | conductor/order pairs | budget failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| 4 | 5 | 3 | 1 | 1 | 0 | 3 | 0 | 0 |
| 6 | 11 | 5 | 7 | 7 | 0 | 5 | 3 | 0 |
| 12 | 19 | 7 | 7 | 6 | 0 | 7 | 5 | 0 |
| 20 | 69 | 13 | 10 | 10 | 0 | 13 | 23 | 0 |
| 70 | 713 | 29 | 130 | 28 | 0 | 29 | 235 | 0 |
| 714 | 22901 | 71 | 4510 | 150 | 0 | 71 | 6806 | 0 |
| 22902 | 10000000 | 97 | 1972035 | 3161 | 0 | 167 | 2408932 | 0 |

Last band: 1256787 distinct conductors, 2408932 possible conductor/order pairs; 2426527 checked bases, 3201474 selected prime labels, 3761953 row evaluations. 2391463 pairs require one basis, 17343 two, 126 three. Rank histogram {"1":1791935,"2":477573,"3":125591,"4":13476,"5":357}. The old 19,766,349 minimal-modulus/order rank checks and the new conductor/order pairs are different worklists; the latter is 87.81% smaller by case count, not a measured runtime or storage improvement. All eight bands pass. The last quadratic band visits 1972035 signed magnitudes and performs only 3161 final shape checks. At cutoff 89, the positive control survives exactly as (D,C)=(-5053620,5053620). The two routes agree.

## 4. Controls and limitations

840 small conductor/order/cutoff cases through 512 independently enumerate the unit quotient by l-th powers and all nonzero functionals. Of these, 728 certified lower bounds are sound and 112 are inconclusive. Known deficient (31,3,2) retained. Mutations reusing a prime, inserting a nonunit row label, and removing a necessary basis are rejected by the actual certificate conditions. These finite tests do not prove the general code-to-theorem relation. The two routes use shared factorization arithmetic. No independent external reproduction or full Lean checker acceptance. The new worklist contains all possible primitive odd conductors, not all primitive characters or all moduli. Distinct conductor counts cannot be added across overlapping caps. The exact minimum cost need not equal the greedy lower bound.

## 5. Completion gates

Prove selected-label rank soundness (not merely full eligible-prime generation) by generalizing the accepted W14 interpretation. Prove pairwise-disjoint budget lower bound for actual W06 suppression. Prove the conductor-order routing completeness from W07, verify exact factors, and then instantiate complete sharded computation, with no missing conductor/order key. For quadratic: verify minSqFac refinement, early cost rejection, complete residue shards and concrete list acceptance. Compose the two branches into the eight interval statements. Independently replay the new dependency cone. Do not claim a full 10M kernel theorem or W09 analytic closure from this numerical checkpoint.

Reproduce: node experiment.js > reproduced.json and compare with verdict.json. The source was executed twice in the session; counts agree. No runtime measurement is claimed. Source mathematics and upstream attribution: W07, W11–W12 and W14E.5 accepted sources and receipts in the research ledger. The disjoint-basis lower bound is an elementary derivation; novelty and priority require specialist review. Justin directed research and acceptance policy; AI assistance in derivation, implementation, execution and reporting.


## 6. Accepted gates and scope reconciliation

The odd selected-label and disjoint-budget argument is accepted (7 audited declarations, [receipt](ODD-KERNEL-RECEIPT.json)). The quadratic repair uses a structural trial stopping at d*d>a rather than minSqFac, preserves reference squarefree/fundamental semantics, validates sign masks, proves early budget rejection and exact covered-shard emptiness (20 audited declarations, [receipt](QUADRATIC-KERNEL-RECEIPT.json)). The executable path satisfies the no-choice audit. The [separate C++17 replay](INDEPENDENT-REPLAY.md) agrees with all numerical band counts. These gates supersede the candidate status in section 5 only for general checker mathematics. Concrete raw odd certificate adaptation, complete conductor-order routing, exact finite checker acceptance and independent proof-export replay are not yet established. No full W14/W09 theorem claim.
