# Frozen statement challenge

Scope: natural logarithms; positive moduli; ordinary Dirichlet characters. General Hecke statements remain outside FM-06. Source citations are pinned in `evidence/statement-manifest.json`.

| ID | Literal mathematical obligation | Source and adjudication |
|---|---|---|
| S01 | For each proper subgroup H of units modulo q, find a positive integer outside H; nonunits are permitted; bound 2 ln²q | Bach 1990, Theorem 2, p.372. Paper says “nontrivial subgroup”; its maximal-subgroup/nonprincipal-character proof establishes the intended proper-subgroup reading. |
| S02 | Same but require gcd(a,q)=1; bound 3 ln²q | Bach Theorem 3, p.372; algorithmic consequences p.373. |
| S03 | S01 with C=2/(ln3)² | Bach p.374 reports computational refinement and optimality. The supplied paper does not provide executable certificates for those computations. |
| S04 | For every q with NeZero q and proper H ≤ (ZMod q)ˣ, a unit a outside H has least residue at most 2 ln²q | Recovered `Ankeny.BachSubgroupBound 2`. Stronger than S01's witness domain and smaller constant than S02. q=1,2 are vacuous; no q=0. |
| S05 | Every odd composite n>1 has positive strong-test witness a≤2 ln²n | `Miller.MillerStatement 2`; n=0,1, even n and runtime are outside that proposition. `Miller.exists_witness_of_bach` additionally gives a<n. |
| S06 | For all N≠0, all Dirichlet characters χ and complex s, Re(s)>1/2 and (χ≠1 or s≠1) imply L(χ,s)≠0 | `Erdos985.DirichletLNonvanishingRightOfHalf`. Includes imprimitive characters. Principal-character pole excluded. Text matches Sernau's source definition, but different Lean/Mathlib pins preclude assuming binary compatibility. |
| S07 | For all n∈ℕ, total executable wrapper returns true iff n.Prime, conditional on S04 | New AllNaturals wrapper reuses `Miller.millerTest_iff_prime`. Build status is recorded separately. |
| S08 | For all n,B∈ℕ, floor(2 ln²n)≤B implies the explicit-cutoff test accepts iff n.Prime, conditional on S04 | New CertifiedCutoff theorem; includes n<2, n=2 and even branches. Specializes to exact floor. Rational-computation-to-floor refinement remains separate. |
| S09 | Dirichlet GRH plus proofs of the exact 15 checker Booleans imply the same Bach unit bound and Miller consequence | CertificateInterface exposes finite obligations as explicit hypotheses. It is a different, more conditional statement than S04 from GRH alone; no full native axiom removal is claimed. |

The `Unconditional/LLSUnconditional.lean` source names `bach2_unconditional`, `leastNonresidue2_unconditional`, `miller2_unconditional` and supplies `LFunction_ne_zero_of_half_lt_re`. It imports `Main` and an additional class-number theorem through an older RH development pinned by the script at full commit 507a75d91d131d627b380df4e32f6e9fb21dd067. Merely reading this application does not verify elaboration or its axiom closure.

The exact old pin's `src/Main.lean` declares `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := UpperTheory.FinalTheorems.everyCharacter`. Its `src/Statements.lean` defines precisely the quantifier shape in S06, and its `lakefile.toml` pins the same Mathlib fc4f59e... . The first root-level Main.lean lookup returned 404 because this project has `srcDir = "src"`; the subsequent source lookup succeeded. Both receipts are preserved. This resolves the interface's source location, not the theorem's transitive proof acceptance.

Final acceptance requires separately exporting and comparing S04–S07 with the intended definitions; no `sorryAx`, no hidden premises, and complete transitive axiom inventory. The 15 native axioms, if present, must be named rather than relabeled as one of the standard three. An accepted proof of a checker Boolean is not by itself the analytic Bach theorem.
