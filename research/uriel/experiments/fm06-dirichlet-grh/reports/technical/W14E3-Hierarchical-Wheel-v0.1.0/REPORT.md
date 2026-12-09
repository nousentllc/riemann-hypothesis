# W14E.3 — Hierarchical signed-wheel coverage

Justin Candler · Nous Enterprises LLC · 9 December 2026 · v0.1.0 · C/N, no new K/R. Companion to W14E.2. Source pin 99f9e1768a7ddfe8faa27c80282ada66c775fa7b.

## Abstract

A flat wheel with a large composite period can waste work enumerating residue classes whose minimum possible cost already exceeds the modulus cap. We derive a disjoint, progressively refined signed-residue tree that preserves the complete candidate set. For the W09 last band, the tree terminates its residue refinement at period 38798760, greater than the cap 10^7, so every surviving residue contains exactly one candidate magnitude. An exhaustive membership comparison against a flat arithmetic scan verifies 19999996 signed magnitudes, with zero disagreements, and reproduces the nonempty cutoff-89 control and empty cutoff-97 result.

## 1. Disjoint lift theorem (C)

A node (s,r,M,K) represents positive magnitudes a≥3 satisfying a≡r (mod M), 0≤r<M, and aK≤B. K is the product of suppressed primes in the prefix, constant on this class. If a new prime p has not been used, set M'=Mp for odd p; the first level instead uses M'=8 to capture the supplementary symbol at two. The children r_j=r+Mj, 0≤j<p, partition the parent progression: every a in the parent has unique j=((a-r)/M) mod p, and r_j is canonical modulo M'. Since p divides M', the new sign bit is constant on a child. Set K_j=Kp if the sign is negative and K_j=K otherwise. Thus aK_j≤B implies aK≤B; the child cannot admit previously excluded values.

For M'≥8 and a≥3, the smallest eligible representative is r_j if r_j≥3, else r_j+M'. Let this be L_j. The exact count of positive candidates in the child is max(0,1+floor((floor(B/K_j)-L_j)/M')), with zero in the negative numerator case. Empty nodes can be omitted without losing a candidate. Recursion with the complete child partition yields coverage by induction. For M'>B all surviving nodes contain exactly one magnitude; terminate refinement and directly evaluate later sign bits. The claim depends on exact prefix signs and complete child indices, not on trusting a producer-supplied list.

For the initial node M=1,r=0,K=1, the first eight residues partition all integers. The initial node is not subjected to the M≥8 lower-bound formula; that formula is used only on children. Both signs are processed. Squarefree and fundamental-discriminant filters are applied after prefix coverage. For interval [A,B], the greatest multiple test A≤floor(B/C)C is exactly equivalent to an eligible multiple.

## 2. Frozen arithmetic test and results (N)

Test domain a=3..10,000,000 for each sign. Prefix fixed at 2,3,5,7,11,13,17,19 before executing the comparison. Tree uses direct square tables; flat route uses Euler power tables, compared at all table residues. Both share a prime-square sieve. The flat scan compares exact membership for every signed magnitude, not just the final empty survivor list; then checks full fundamental-discriminant survivors at y=89 and y=97. No randomness or external preregistration. Branch tests count all candidate child residues actually examined by the tree, including rejected children; magnitude visits are candidate magnitudes represented at each level (not execution time).

| Last prime | Period | Child tests | Pruned children | Active residues | Magnitudes represented |
|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 16 | 0 | 16 | 17499996 |
| 3 | 24 | 48 | 0 | 48 | 13611106 |
| 5 | 120 | 240 | 0 | 240 | 9255555 |
| 7 | 840 | 1680 | 0 | 1680 | 5855552 |
| 11 | 9240 | 18480 | 84 | 18396 | 3435909 |
| 13 | 120120 | 239148 | 76882 | 162266 | 1972035 |
| 17 | 2042040 | 2758522 | 2171084 | 587438 | 1098652 |
| 19 | 38798760 | 11161322 | 10555454 | 605868 | 605868 |

At prefix 13, 1972035 magnitudes remain, matching W14E.2's wheel count. At prefix 19, 605868 remain, of which 161437 are fundamental. This represents a 69.2770% reduction in magnitudes reaching later prime tests relative to the prefix-13 wheel. It does NOT establish a CPU/RSS speedup: child expansion and stored states cost resources, and the audit deliberately enumerates all child indices. Flat direct membership agrees at all 19999996 signed magnitudes. Cutoff 89 returns exactly [[-5053620,5053620]] and 97 returns []. Omitting the one positive control is rejected by comparison.

## 3. Implications and unresolved gates

The coverage tree is a candidate proof representation, not an optimization claim based on runtime measurements. It replaces a flat scan over a potentially enormous wheel period with reachable nodes and exact, inductively justified omission. In a kernel implementation, a checker must validate the complete finite child range, exact prefix product and prime-period invariant; verify disjoint coverage using the quotient/remainder identity, not a count or digest alone. The current tests only exercise a fixed cap and prefix. Avoid extrapolating to 10^11.

H1: hierarchical coverage reduces proof data when surviving progressions are sparse. H2: node expansion and proof overhead may dominate, despite fewer magnitude checks. H3: a hybrid tree-to-flat transition at M>B or another measured frontier may be superior. Distinguish these through matched workload data/elaboration/checker measurements, not candidate counts. Next gate: implement and prove a recursive child coverage theorem and exact prefix product semantics after the W14E.2 local and signed-list gates; measure matched workload at small caps before any large proof. Global CRT/Kronecker transport, discriminant-bit equivalence and full finite kernel coverage remain open.

Reproduce with `node experiment.js > reproduced.json`; compare to verdict.json. Exact source executed in-session. Source-derived mathematical inputs: pinned W14E WheelArithmetic.lean and W06 inverse-cost theorem; classical character correspondence in W14E.2. No new K/R or literature priority claim.

Human–AI disclosure: Justin directs the research and acceptance policy; Uriel developed the coverage decomposition, arithmetic test, report and repository integration. Author/specialist review pending.
