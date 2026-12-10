# Riemann research studies

The fork opens on `main`, which holds the formalization and its build instructions. Our study files live on the research branch and dedicated experiment branches. The links below open each study at its recorded commit, so you can browse them directly from `main`.

**42 experiment branches and 13 related editions.** [Current research catalog, map, and verification notes](https://github.com/nousentllc/riemann-hypothesis/tree/research/uriel/research/uriel/portfolio) · [Research branch](https://github.com/nousentllc/riemann-hypothesis/tree/research/uriel) · [Older package downloads](https://github.com/nousentllc/riemann-hypothesis/tree/research/uriel/research/uriel/portfolio/legacy-packages)

## Dirichlet nonvanishing and primality testing

**W14E.7 / W14D.5 — current accepted checkpoint, 9 December 2026.** All eight signed quadratic empty-candidate-list theorems are now accepted by stock Lean through 10 million, including the final 120,120-residue wheel (3,760 shard checks, 16 groups and final assembly; all 18 jobs in run 48465806668 passed). The raw odd-conductor budget checker and exact zero-cutoff routing passed 13 new interface declarations; complete concrete odd conductor domain through 512 at y=167 passed 32 generated declarations in run 48466015553 (168 pairs, all omission/corruption controls rejected). Current historical interface inventory: **458 audited declarations / 175 independently replayed roots**. Track 4,420 newly generated concrete declarations separately, not as original mathematical results. Larger odd-order domains, eight-band all-order composition and independent proof-export replay remain open; no W09 sharp-bound closure. [Quadratic receipt](https://github.com/nousentllc/riemann-hypothesis/blob/aa022a4f9dd0096ffb3ecc56b343823bc734ee2b/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E7-Quadratic-Execution-v0.1.0/FINAL-RECEIPT.json) · [Odd receipt](https://github.com/nousentllc/riemann-hypothesis/blob/aa022a4f9dd0096ffb3ecc56b343823bc734ee2b/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14D5-Odd-Execution-v0.1.0/KERNEL-RECEIPT.json) · [Ledger](https://github.com/nousentllc/riemann-hypothesis/blob/aa022a4f9dd0096ffb3ecc56b343823bc734ee2b/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md) · [Synthesis register](https://github.com/nousentllc/riemann-hypothesis/blob/aa022a4f9dd0096ffb3ecc56b343823bc734ee2b/research/uriel/experiments/fm06-dirichlet-grh/reports/SYNTHESIS-REGISTER.md).

**From Proof Architecture to Certified Knowledge · v0.1.0.** Overarching synthesis: 41 pages, 55 historical study entries, 62 references. Six original editorial files are archived and byte-verified, along with the expected manifest and custody record. The exact full source/PDF ZIP has been verified locally; remote binary and remaining source transfer are pending. [Archival checkpoint](https://github.com/nousentllc/riemann-hypothesis/tree/aca15dbb8d207028443a837ad77d77d334d02a88/research/uriel/portfolio/publication-archive/proof-architecture-synthesis/v0.1.0) · [Publication register](https://github.com/nousentllc/riemann-hypothesis/blob/aca15dbb8d207028443a837ad77d77d334d02a88/research/uriel/portfolio/publication-archive/proof-architecture-synthesis/v0.1.0/PUBLICATION-REGISTER.md). The existing Ramified Gram Fiber paper and FM-06 monograph remain unchanged.

**The Finite Proof and the Open Premise · v8, 187 pages (current Git edition).** Stock Lean and verified con-ron accepted the same 4.96 GB export containing the discharged Bach and Miller bounds and the all-input correctness proof for the terminating Lean Miller reference. All three applications use the three standard Lean axioms.

Bach’s explicit bounds and Miller’s primality test supply the mathematical setting. Sernau’s shorter development, based on Alpöge’s work, supplies the Dirichlet nonvanishing proof. The LLS, Ankeny and Miller projects supply the reductions. FM-06 replaced all fifteen native-computation dependencies in the pinned LLS finite reduction across 16,927 scheduled blocks. The completed Lean reference computes the exact logarithmic floor; the coefficient-2 unit-subgroup bound is distinct from parallel nonunit-allowed Miller witness results. Sutherland’s verification record supplies the shorter-proof benchmark, and Cinna Davis supplied the repository lead. Justin Candler directed the research and co-designed and implemented the experiments with AI assistance.

Formal Result 16.1 names the three Lean declarations. The revised ending explains how the finite certificates and Sernau’s nonvanishing proof combine, and the paper states the scope of the exact cutoff guarantee and the separate sharp-coefficient investigation.

[187-page PDF](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.pdf) · [Editable TeX](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.tex) · [Reproducibility ZIP](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/The-Finite-Proof-and-the-Open-Premise-v8.zip) · [Proof-route diagram](https://github.com/nousentllc/riemann-hypothesis/blob/107a1194d4f48458a66340935fb889d03b13ab09/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-evidence-linked/FM06-Proof-Routes-v6.pdf)

[FM-06 research overview, related work and chapter guide](https://github.com/nousentllc/riemann-hypothesis/blob/experiments/fm06-dirichlet-grh-public/research/uriel/experiments/fm06-dirichlet-grh/README.md) · [Post-Sernau supplement](https://github.com/nousentllc/riemann-hypothesis/tree/e332fa43826532542c509a6a81f90dd7d92e8fe6/research/uriel/experiments/fm06-dirichlet-grh/reports/supplements/post-sernau-dirichlet-grh)

**Joint Lean replay.** Source-built con-ron accepted 493,483 solution declarations in verified comparison mode and justified the three application theorems and the reference function declaration against a 15,990-record independent Mathlib challenge. Stock Lean replayed the same export on a 24 GiB Mac. [Code and checker receipts](https://github.com/nousentllc/riemann-hypothesis/blob/e332fa43826532542c509a6a81f90dd7d92e8fe6/research/uriel/experiments/fm06-dirichlet-grh/records/shorter-provider-replay/README.md)

[Zenodo archive (v7)](https://doi.org/10.5281/zenodo.24949703) · [alphaXiv archive](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences)

**FM-06 working research series · v0.2.0 · 9 December 2026 (94 pages).** Four separate manuscripts: The Dirichlet Research Program (30 pp.), A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups (18 pp.), From Enumeration to Certification (26 pp.), and Beyond Random Generation (20 pp.). New scoped evidence includes an independent numerical formulation for all 12 W09 middle cells, an 82,020-case odd-order arithmetic audit without disagreements, and a locally frozen quadratic-obstruction follow-up on (2B,3B]. At cutoff 97 the magnitude-stratified predictor reduces absolute error by 63.85% against the same-training pooled refit. **Working drafts, not accepted journal papers; binary and full source-package transfer pending.** [Series catalog](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/README.md) · [Artifact hashes](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/ARTIFACTS.md) · [Claim boundaries](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/CLAIM-BOUNDARIES.md).

**Bach–Huelsbergen continuation.** The historical all-order computational record frontier remains 100 billion (24 strict records, max 167; N level). 318 audited Lean declarations and 175 distinct independently replayed roots include definitions and controls; no end-to-end 100B kernel certificate. W09 has eight numerically supported bands through 10 million, 12 middle cells, and conditional LLS tail; the sharp bound remains a candidate pending specialist and formal closure. Stage B2 is INCOMPLETE overall: six data compiles and all 18 optimized trials passed, ten reference trials passed and eight timed out. [Authoritative research ledger](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md) · [Current technical report index](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/README.md) · [Detailed Stage B2 receipt](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.0/STAGE-B2.md) · [Historical 24-record table](https://github.com/nousentllc/riemann-hypothesis/blob/b37419e3ce70e3acd295d32efc5ca605bf558a74/research/uriel/experiments/fm06-dirichlet-grh/continuation-2026-12-09/records-through-1e11.csv). The v8 monograph and its existing release links are unchanged.

**W14E continuation · 9 December 2026.** The new W14E.2 and W14E.3 technical reports preserve the exact mathematical and computational progression. The direct square-quotient audit matches 312 primitive quadratic signatures; all eight quadratic-only finite bands pass numerically, with the last band's quadratic cutoff tightened to 97 (one survivor at 89). Hierarchical wheel refinement agrees on 19,999,996 signed magnitudes and reduces the remaining candidate count from 1,972,035 at prefix 13 to 605,868 at prefix 19; no measured speedup is claimed. Both repaired Lean jobs passed run 48424341763 (35 additional audited declarations; overall 353 K roots, 175 independently replayed R roots). Global CRT/Kronecker semantics, discriminant-bit interpretation, recursive hierarchical proof, complete finite kernel coverage and new independent replay remain open. [Synthesis register](https://github.com/nousentllc/riemann-hypothesis/blob/1fd2b814918f4dea88d80995035eeeb7eed44e9c/research/uriel/experiments/fm06-dirichlet-grh/reports/SYNTHESIS-REGISTER.md) · [W14E.2](https://github.com/nousentllc/riemann-hypothesis/blob/1fd2b814918f4dea88d80995035eeeb7eed44e9c/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E2-Quadratic-Correspondence-v0.1.0/README.md) · [W14E.3](https://github.com/nousentllc/riemann-hypothesis/blob/1fd2b814918f4dea88d80995035eeeb7eed44e9c/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E3-Hierarchical-Wheel-v0.1.0/README.md) · [Exact kernel receipt](https://github.com/nousentllc/riemann-hypothesis/blob/1fd2b814918f4dea88d80995035eeeb7eed44e9c/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E2-Quadratic-Correspondence-v0.1.0/KERNEL-RECEIPT.json).

**W14E.4 — CRT, sign semantics and prime-star transport · 9 December 2026.** The direct character-space audit through conductor 512 checks 2,347 ordered coprime splits, 12,287 character decompositions and conductor products, and 1,604,675 unit evaluations without disagreement. All three scoped Lean jobs passed run 48432045221: 13 binary CRT/local-primitivity declarations, 9 reference sign/shape semantics declarations, 12 prime-star/list symbol transport declarations (34 distinct new roots, cumulative **387 audited declarations / 175 independently replayed roots**; includes definitions and controls). The first semantic failure and exact repair are preserved. Global primitive-character representation, signed-shape construction, suppression-cost equality, scalable finite coverage and independent replay remain open. [Technical report](https://github.com/nousentllc/riemann-hypothesis/blob/012ebf94648e1c7ffec807a5e1e118c3eb168c48/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E4-CRT-Semantics-v0.1.0/README.md) · [Exact terminal receipt](https://github.com/nousentllc/riemann-hypothesis/blob/012ebf94648e1c7ffec807a5e1e118c3eb168c48/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E4-CRT-Semantics-v0.1.0/KERNEL-RECEIPT.json) · [Current synthesis register](https://github.com/nousentllc/riemann-hypothesis/blob/012ebf94648e1c7ffec807a5e1e118c3eb168c48/research/uriel/experiments/fm06-dirichlet-grh/reports/SYNTHESIS-REGISTER.md) · [Current research ledger](https://github.com/nousentllc/riemann-hypothesis/blob/012ebf94648e1c7ffec807a5e1e118c3eb168c48/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md).

**W14E.5 — Global representation and W06 cost · final accepted status, 9 December 2026.** Exact bounded audit through level 2048: 1,248 primitive quadratic signatures, 1,278,951 residue comparisons, 8,736 exact cost equalities and 14,322 direct/induced quadratic-incidence comparisons across seven cutoffs, all agree. All final scoped Lean jobs passed runs 48436877646 and 48436877854: 31 distinct wave roots, cumulative **418 audited declarations / 175 independently replayed roots** (includes definitions and controls). Actual primitive order-two signed representation and mixed-cutoff all-order certificate interface are accepted, with finite acceptance premises still explicit. W14E.6 scalable quadratic and W14D.4 odd-order finite execution remain open; no full 10M kernel proof or new independent replay. [Technical checkpoint](https://github.com/nousentllc/riemann-hypothesis/blob/547e6441149916eb0b6d8cc07d62d473a620590b/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E5-Global-Representation-v0.1.0/README.md) · [Final exact receipt](https://github.com/nousentllc/riemann-hypothesis/blob/547e6441149916eb0b6d8cc07d62d473a620590b/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W14E5-Global-Representation-v0.1.0/FINAL-KERNEL-RECEIPT.json) · [Completion roadmap](https://github.com/nousentllc/riemann-hypothesis/blob/547e6441149916eb0b6d8cc07d62d473a620590b/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-COMPLETION-ROADMAP-2026-12-09.md) · [Current synthesis register](https://github.com/nousentllc/riemann-hypothesis/blob/547e6441149916eb0b6d8cc07d62d473a620590b/research/uriel/experiments/fm06-dirichlet-grh/reports/SYNTHESIS-REGISTER.md) · [Current research ledger](https://github.com/nousentllc/riemann-hypothesis/blob/547e6441149916eb0b6d8cc07d62d473a620590b/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md).

## Earlier papers and completed experiments

The [publication archive](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive) contains the restored manuscripts, editable sources, earlier and corrected ZIPs, and findings that were previously filed in the workspace or Drive-era collection. The archive index links every section and records each file's checksum.

- [Hosted-reader synthesis and its source experiments](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/finite-reader-synthesis)
- [Nonvanishing and Belief Drift](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/weil-block-binary-drift)
- [Slot 3 Witness Experiment](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/slot-three-paper) and [Which Distinctions Must a Witness Preserve?](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/witness-distinctions)
- [Stable-range theta](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/theta-stable-range) and [Siegel–Weil constant-term editions](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/siegel-weil-constant-term)
- [Changing-cutoff reader](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/changing-cutoff-reader) and [independent companion-fiber counts](https://github.com/nousentllc/riemann-hypothesis/tree/32babcca9df1b672cf013625156870bc6947020a/research/uriel/portfolio/publication-archive/companion-independent-counts)

## Papers and reading aids on the research branch

- [Ramified Gram-fiber mass classes, fourth edition](https://github.com/nousentllc/riemann-hypothesis/tree/248c8f4838155354c024a6224690245067edb102/research/uriel/experiments/ramified-unit-classification) Lean verifies exactly two original masses at valuation 4k. The parity of the coefficient of √2 in the residual unit determines the sign.
- [Ramified companion fibers, third edition](https://github.com/nousentllc/riemann-hypothesis/tree/1747b933087347e26863fbcb3dbb82debd0441e0/research/uriel/experiments/ramified-companion-lean) Lean proves sharp stabilization at depth 4k+2 and transports the mass 2 − 2/256^k to the original lattice.
- [Ramified companion fibers, second edition](https://github.com/nousentllc/riemann-hypothesis/tree/1da9522e3ada6c5af62c014ea76e77cc40ff3676/research/uriel/portfolio/ramified-companion/paper) contains the revised PDF, editable LuaLaTeX, and ZIP.
- [Compact proof audit](https://github.com/nousentllc/riemann-hypothesis/tree/1da9522e3ada6c5af62c014ea76e77cc40ff3676/research/uriel/portfolio/compact-proof-audit) follows the signed auxiliary cutoff and rank deficit.
- [Declaration route](https://github.com/nousentllc/riemann-hypothesis/tree/1da9522e3ada6c5af62c014ea76e77cc40ff3676/research/uriel/portfolio/declaration-graph) traces the original RH statement to the rank-one normalization.

## Study branches and related editions

### Proof architecture & prime windows

- [Initial five probes](https://github.com/nousentllc/riemann-hypothesis/tree/829e7bd067dc35da7a6c5085e45abc00d4e5d0b3/research/uriel/experiments/initial)
- [Localized window replay](https://github.com/nousentllc/riemann-hypothesis/tree/b616d08a805e05e358ad0d2b3cd7b180e058a19e/research/uriel/experiments/second)
- [Stable-range theta lifts](https://github.com/nousentllc/riemann-hypothesis/tree/003f8090b9894fb955d0925ea1b7f7da64a823c3/research/uriel/experiments/stable-range-theta)
- [Siegel–Weil constant term](https://github.com/nousentllc/riemann-hypothesis/tree/2c03d15e908bcbe4aae3c94a87c7ada402cd7911/research/uriel/experiments/siegel-weil-constant-term)
- [A zero and the prime windows](https://github.com/nousentllc/riemann-hypothesis/tree/b7b5bc6e5e6814f654753fcbd5f45fecf370344c/research/uriel/experiments/zero-and-arithmetic-windows)
- [Cofinal endpoints](https://github.com/nousentllc/riemann-hypothesis/tree/d79bd956c6fb2b8a3de51b606765be81d24fb1fc/research/uriel/experiments/cofinal-endpoint-certificates)
- [Exceptional bands](https://github.com/nousentllc/riemann-hypothesis/tree/5396aa19afa70189268f80237c7897cdce426e24/research/uriel/experiments/exceptional-band-mass)
- [Windows and prime remainder](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/window-remainder-architecture)

Related editions and substudies

- [Common interfaces](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/upstream-interface-comparison)
- [Joint critical edition](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/proof-interfaces-critical-edition)

### Arithmetic witnesses & exceptions

- [One PairRow and one host](https://github.com/nousentllc/riemann-hypothesis/tree/bafda6a5728eb08b601943f0c9cb1d38d27c03a9/research/uriel/experiments/joint-witness)
- [Slot three, specified centers](https://github.com/nousentllc/riemann-hypothesis/tree/4b1c9fbbfb9bc50a3f791c2c1f3d7f2adb336c87/research/uriel/experiments/slot-three)
- [Class ascent over Q(ζ₃)](https://github.com/nousentllc/riemann-hypothesis/tree/e674cb750ef96b2f5e7cd46586ea4edb9998715a/research/uriel/experiments/ascent-witness)
- [Selection on one retained host](https://github.com/nousentllc/riemann-hypothesis/tree/9ac7e1b546b132edde02709e1c0af1bfccd40755/research/uriel/experiments/retained-host)
- [Two selections across a gap](https://github.com/nousentllc/riemann-hypothesis/tree/0b9ed6f42cccf214e7e196f2e129ea1e3b1b5987/research/uriel/experiments/prescribed-gap-witnesses)
- [Fixed slot at seven](https://github.com/nousentllc/riemann-hypothesis/tree/4f0a1148df04b3f12ea05431b20165880342b11b/research/uriel/experiments/cyclotomic-slot-seven)

Related editions and substudies

- [Recovering the arithmetic witness](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/fixed-datum-host-expanded)
- [Selected places and signed indices](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/selected-place-transport-expanded)
- [Recovering the arithmetic witness, first edition](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/fixed-datum-host)
- [Selected places and signed indices, first edition](https://github.com/nousentllc/riemann-hypothesis/tree/43141b319692e076cd6f6132534a3bec9f86fa39/research/uriel/experiments/selected-place-transport)

### Orbit losses & recovery

- [Weighted orbit test](https://github.com/nousentllc/riemann-hypothesis/tree/4140d06dcda9a3e948395fb72b7333eb6ca9c1dd/research/uriel/experiments/weighted-orbit)
- [Bad-orbit costs](https://github.com/nousentllc/riemann-hypothesis/tree/1f15c9441034d5d74949d25a498937653f6779a7/research/uriel/experiments/orbit-loss-trace)
- [Which primes are served?](https://github.com/nousentllc/riemann-hypothesis/tree/1d893ba17074fc74c4546e4a49e38af18f774829/research/uriel/experiments/served-prime-study)
- [Odd-position charge](https://github.com/nousentllc/riemann-hypothesis/tree/ab18d856b6989f7bcb05e486ca720aa9016f3268/research/uriel/experiments/odd-position-study)
- [Actual gain against the fallback](https://github.com/nousentllc/riemann-hypothesis/tree/3dedd2d81a54d046e3c12ef78df9d9fd0c2ad6dc/research/uriel/experiments/actual-gain-study)
- [Recovery under the original score](https://github.com/nousentllc/riemann-hypothesis/tree/a71afc29237a4b0ae379ff8be7d58310afb80d99/research/uriel/experiments/incumbent-recovery-study)
- [Recovery frontier](https://github.com/nousentllc/riemann-hypothesis/tree/f667dea291ef2a5b204810ad63611ef6b718b18a/research/uriel/experiments/recovery-frontier)
- [A hand certificate for ten percent](https://github.com/nousentllc/riemann-hypothesis/tree/d67de1f6716496b98c8f0eb9f16b2a38c4f789c4/research/uriel/experiments/ten-percent-study)
- [64-cycle optimization](https://github.com/nousentllc/riemann-hypothesis/tree/4f6f7767efdff49863210284eeca23353cd7ffa9/research/uriel/experiments/cycle64-optimization)

### Same-set Frobenius & gain

- [Original versus compact spacing](https://github.com/nousentllc/riemann-hypothesis/tree/d5cdf95bdb5634d812782c464e799f8f5d0546ee/research/uriel/experiments/frobenius-spacing)
- [Frobenius premium in the arithmetic window](https://github.com/nousentllc/riemann-hypothesis/tree/80555206be28204b1d0a9063f54c8f1e2b5fd70d/research/uriel/experiments/frobenius-window-survival)

Related editions and substudies

- [Two odd Frobenius partners](https://github.com/nousentllc/riemann-hypothesis/tree/80555206be28204b1d0a9063f54c8f1e2b5fd70d/research/uriel/experiments/global-frobenius)
- [Same-set positive gain](https://github.com/nousentllc/riemann-hypothesis/tree/80555206be28204b1d0a9063f54c8f1e2b5fd70d/research/uriel/experiments/frobenius-gain-gates)

### Local density & normalization

- [Rank-one growth](https://github.com/nousentllc/riemann-hypothesis/tree/609877747df336e925a39085acf02c8f994f66a3/research/uriel/experiments/rank-one-growth)
- [Dyadic fiber](https://github.com/nousentllc/riemann-hypothesis/tree/0cce5c50f1468cc7519e6eb2e18386556c4cfdd8/research/uriel/experiments/dyadic-fiber)
- [Gaussian target one](https://github.com/nousentllc/riemann-hypothesis/tree/49feb57ded97dfd384aae1c86538df32fea856a9/research/uriel/experiments/gaussian-target-one)
- [Gaussian target four](https://github.com/nousentllc/riemann-hypothesis/tree/b4d12e0825d2191f38fdfb5e97b327c8c8ad1b3d/research/uriel/experiments/gaussian-target-four)
- [Growth on a progression](https://github.com/nousentllc/riemann-hypothesis/tree/e3bf793943ea2f2eab748816b974a8a0c11bdbbe/research/uriel/experiments/parallel-growth)
- [Exact support and uncapped growth](https://github.com/nousentllc/riemann-hypothesis/tree/12695d4031eea7e561515ac92758a487d6d48ac5/research/uriel/experiments/uncapped-growth)
- [Ramified reading and literature](https://github.com/nousentllc/riemann-hypothesis/tree/b040ed9063835e90efdecd1e4350ed35708317c0/research/uriel/experiments/uncapped-growth)
- [Ramified Gram fiber](https://github.com/nousentllc/riemann-hypothesis/tree/63c06fe44eb700e4550e4a2b70adafe09cb1ff9b/research/uriel/experiments/ramified-gram-bridge)
- [Ramified square dilates](https://github.com/nousentllc/riemann-hypothesis/tree/17263859a4d27c62cfc67571737355f61a080806/research/uriel/experiments/ramified-square-dilates)
- [Target-four Haar and valuation strata](https://github.com/nousentllc/riemann-hypothesis/tree/25a06cea18926d375c63cf45d51693a98d821cae/research/uriel/experiments/target-four-haar)

Related editions and substudies

- [Regular chart at 4i](https://github.com/nousentllc/riemann-hypothesis/tree/25a06cea18926d375c63cf45d51693a98d821cae/research/uriel/experiments/target-four-regular-chart)
- [Two pivots on one fiber](https://github.com/nousentllc/riemann-hypothesis/tree/25a06cea18926d375c63cf45d51693a98d821cae/research/uriel/experiments/target-four-chart-overlap)

### Proof-reading experiments

- [One lookup](https://github.com/nousentllc/riemann-hypothesis/tree/42b3ce4890b5c6a584af26d34bbc54f177517871/research/uriel/experiments/binary-proof-audit-transfer)
- [Threshold diagnostic](https://github.com/nousentllc/riemann-hypothesis/tree/90729bccc20c8f941bb79494861702259bcaddbb/research/uriel/experiments/circuit-threshold-diagnostic)
- [Decisive reading](https://github.com/nousentllc/riemann-hypothesis/tree/03854270b77458b2b8f30e74049c142d9bb3c3a1/research/uriel/experiments/forced-reading-audit)
- [Mark versus filter](https://github.com/nousentllc/riemann-hypothesis/tree/2462c0f0b4b7c34052121dacab60833d58b34c4a/research/uriel/experiments/marked-reading-audit)
- [Label before deciding](https://github.com/nousentllc/riemann-hypothesis/tree/e7a01b2d19e61e77b97ece9f1b48d48bb761e186/research/uriel/experiments/label-first-verdict)
- [At least one versus both](https://github.com/nousentllc/riemann-hypothesis/tree/4288df5b22461eee3ad77a15802f80b53a6be527/research/uriel/experiments/quantifier-scope)
- [Checkpoint intervention](https://github.com/nousentllc/riemann-hypothesis/tree/4d4869956c394f4e2279765baf84a4d431f3e63e/research/uriel/experiments/checkpoint-intervention)

Related editions and substudies

- [Shortcut diagnostic](https://github.com/nousentllc/riemann-hypothesis/tree/42b3ce4890b5c6a584af26d34bbc54f177517871/research/uriel/experiments/binary-proof-audit-transfer/diagnostics)

This is the GitHub publication index. See the current research catalog for later updates, source pins, and access to the release materials recorded here.
