# The shorter Dirichlet GRH proof and FM-06

Assessment dated 6 December 2026; current-edition pointers refreshed 7 December. The 185-page v7 paper is available at [Zenodo v7](https://doi.org/10.5281/zenodo.24949703) and in the [current Git edition](reports/connected-edition-evidence-linked/README.md). The earlier [v5](https://doi.org/10.5281/zenodo.24888042) remains historical.

## What the shorter proof changes

Luke Sernau’s [shorter development](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207), based on Levent Alpöge’s original Lean work, gives FM-06 a second source for the analytic premise. Andrew Sutherland reports acceptance of both shorter editions, including their five-statement comparison and three-axiom audits. The theorem relevant here is `LFunction_ne_zero_of_half_lt_re`. It covers every nonzero natural modulus and all complex Dirichlet characters, with the principal-character case at the pole excluded. The verified top-level statements also include ordinary RH. The five-root logs and exports are available in [Sutherland’s shorter-proof record](https://math.mit.edu/~drew/shortgrh/).

| Input | Export bytes | Stock `leanchecker --from-export` |
|---|---:|---|
| Shorter readable, five roots | 4,485,867,644 | Accepted, 29 min 29.49 s, 6.24 GiB peak RSS |
| Shorter compact, five roots | 5,172,274,528 | Accepted, 33 min 05.46 s, 7.00 GiB peak RSS |
| FM-06 community-port provider, one root | 61,614,167,571 | No full verdict from stock Lean |

The shorter times and peaks are Sutherland’s standalone runs on his larger AWS machine. Both logs record zero major page faults. The readable five-root stream is about one fourteenth the size of our single-root provider stream. It is also smaller and faster in these stock runs than the edition called compact. The readable provider was selected for the completed stock-plus-con-ron FM-06 replay. The compact edition is the stronger starting point if lean4lean is also required. Sutherland reports roughly 332 GB for lean4lean on readable versus 7 GB on compact. These are different proof artifacts and toolchains on different systems, so the measurements give a feasibility baseline for a new build. They do not identify the cause of the earlier stock Lean memory growth or predict the requirements of the combined FM-06 export. [Readable stock log](https://math.mit.edu/~drew/shortgrh/readable-standalone-lean-default-kernel.log) · [Compact stock log](https://math.mit.edu/~drew/shortgrh/compact-standalone-lean-default-kernel.log) · [Checker comparison](https://math.mit.edu/~drew/shortgrh/#what-was-verified)

## Interface and toolchain check

For the analytic proof’s divisibility step, [The Change of Directions](reports/supplements/null-frame-lemma/README.md) gives a prose derivation of `New.exists_newDirection_dvd` at the pinned readable revision and explains its role in the count. Its finite computation checks the cost and coverage model. The existing joint replay supplies the kernel verdict for the FM-06 applications.

We fetched the four pinned Lean sources below. Both shorter `Statements.lean` files match byte for byte. The body of `DirichletLNonvanishingRightOfHalf` is also byte-identical across those two files, our provider’s statement file, and the pinned `Erdos985` consumer definition. To repeat the comparison, read the bytes after the line `def DirichletLNonvanishingRightOfHalf : Prop :=` through the first blank line, excluding the line ending immediately before that blank line. The SHA-256 of that body is `cb53a15ce9cc8e9a5aa13e54df8879d02de3b5aa551a569391b1bd0a6b1c7981`. [Readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean) · [Compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean) · [FM-06 provider](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Statements.lean) · [FM-06 consumer](https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Statement.lean)

| Environment | Lean | Mathlib |
|---|---|---|
| Sernau, checked revision | 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| FM-06 pinned community-port provider | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

The source agreement identifies the proposition to test. Lean must still elaborate the provider theorem and the consumer application in one environment. Sutherland’s comparison across the *original* Alpöge release and Sernau’s shorter proof also reports differences deeper in the Mathlib dependency closure, despite matching top-level forms. That is a separate comparison from the FM-06 pin above. [Shorter manifest](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/lake-manifest.json) · [FM-06 provider manifest](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/lake-manifest.json) · [Sutherland’s statement comparison](https://math.mit.edu/~drew/shortgrh/#the-statements)

## FM-06 status and closure test

- **Finite certification and conditional implications.** The 16,927 scheduled blocks and the replacement of all fifteen native-computation dependencies are results about the FM-06 finite certificates and their consumer. The alternative provider supplies only the analytic premise. It leaves the witness bounds, exact cutoff arithmetic and conditional checker receipts intact.
- **Historical applications.** Source-built con-ron accepted the original FM-06 provider stream and accepted the discharged Bach and Miller pair against the Mathlib challenge. Stock Lean did not reach a full verdict on either archived FM-06 stream. The all-input Miller reference follows from the checked Bach bound and the separately checked arithmetic implication. Both checks of the single linked FM-06 candidate stopped at the local memory guard. Acceptance of the shorter exports concerns their five RH/GRH roots. The FM-06 application roots are separate targets.
- **Useful precedent.** Sutherland’s shorter-proof page also records a same-toolchain, end-to-end application to Schoenfeld’s bound using an independent challenge. This is a precedent for the composition and comparison completed in FM-06. It proves a different arithmetic consequence. [Schoenfeld verification](https://math.mit.edu/~drew/shortgrh/#an-arithmetic-consequence-schoenfelds-bound)

The exact Lean 4.35.0 and Mathlib `56a00585` route completed on 6 December 2026. All 803 readable-provider modules and 823 modules in the narrowed FM-06 consumer compiled. Stock Lean and source-built verified con-ron accepted one directly exported proof for the three applications. The stream is 4,960,411,841 bytes, with SHA-256 `7449de79b0ce3d17208f8cabdf519af37e161a228c43b6fd8211480d7bab5ecc`. Con-ron matched the three application statements to the independent challenge and accepted 493,483 solution declarations. [Types, hashes, commands and checker receipts](records/shorter-provider-replay/README.md)
