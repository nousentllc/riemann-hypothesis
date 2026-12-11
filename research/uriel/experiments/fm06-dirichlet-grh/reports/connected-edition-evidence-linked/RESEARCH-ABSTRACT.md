# The Finite Proof and the Open Premise

*From Dirichlet Nonvanishing to Verified Primality*

## Abstract

This monograph studies how analytic number theory can be translated into finite certificates and a verified algorithm for deciding primality. Its central connection runs from nonvanishing statements for Dirichlet L-functions, through bounds on small witnesses outside proper subgroups of multiplicative groups of units modulo integers, to deterministic Miller primality testing. The investigation follows both the mathematical argument and the computational evidence needed to check that argument independently.

Building on the reductions of Bach, Miller, and Lamzouri, Li and Soundararajan, we combine Luke Sernau’s readable Lean development of Dirichlet nonvanishing, based on Levent Alpöge’s original formal work, with certified finite reductions and exact executable arithmetic. We replace fifteen additional native-computation trust dependencies with kernel-checked certificates for 16,927 scheduled blocks. Exact arithmetic, finite-group generation, and Chinese-remainder lifting supply the certificates and their composition. The integrated development establishes the coefficient-2 Bach unit-subgroup bound, the corresponding Miller strong-witness bound, and correctness of a terminating Lean Miller reference for every natural-number input.

The executable reference computes the exact cutoff ⌊2(log n)²⌋ using rational enclosures, with a formal termination argument for precision refinement. Boundary experiments show how floating-point evaluation can change the prescribed testing range, while recording unchanged primality classifications on the tested corpus. Stock Lean and the independently implemented con-ron checker accepted the same 4.96 GB proof export under the three standard Lean axioms. The three application statements were also verified against separately written Mathlib-only specifications.

Controlled experiments examine proof completeness, serialization fidelity, cross-toolchain agreement, and memory growth during verification. An omitted-theorem control demonstrates why acceptance of an export must be accompanied by an inventory of the statements it actually proves. These experiments make the assumptions, software dependencies, and limits of each verification result explicit.

The related arithmetic investigations reconstruct 24 strict generating-cutoff records through 100 billion moduli, with maximum threshold 167, and establish a separate Lean-accepted finite generating-witness bound through ten million moduli, strict above three. These results have different verification scopes: the larger census is computational, and independent export replay of the ten-million theorem remains open. The formalized composition for the sharp global bound still assumes twelve middle-range analytic exclusions and a precise Dirichlet nonvanishing proposition. Companion studies address quadratic-character obstructions, quantitative cutoff complexity, and exporter behavior. Together, the mathematical development and its experimental record provide a documented account of how analytic premises, finite computation, formal proof, and executable correctness are connected.

## Edition note

Version 9, 11 December 2026, 192 pages. This edition consolidates the original proof and independent verification record with the subsequent arithmetic and certification studies. The original three-theorem replay is unchanged.

## Sources and attribution

This public description summarizes the [monograph](The-Finite-Proof-and-the-Open-Premise-v9.pdf), particularly its abstract, Research Contributions, and Section 17.6. Detailed evidence and limitations are indexed in the [release audit](V9-RELEASE-CANDIDATE.md). The five related specialist papers retain their separate publication identities.
