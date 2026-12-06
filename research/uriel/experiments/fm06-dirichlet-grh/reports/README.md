# FM-06 technical reports

**Current Git edition · December 5, 2026.** The 168-page edition brings together the conditional Bach–Miller verification, the declaration-level stock Lean trace and the record-table comparison in Chapter 17. Bach’s errata credits Steven Finch. Both ten-million computations retain two original records omitted from the errata, `G(2,225,685) = 73` and `G(3,442,296) = 79`. [168-page paper](connected-edition-table1-review/edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Table-1-Review.pdf) · [Editable TeX](connected-edition-table1-review/edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Table-1-Review.tex) · [Reproducibility ZIP](connected-edition-table1-review/FM06-Table-1-Review-Reproducibility.zip) · [Table 1 companion](connected-edition-table1-review/edition/companions/Bach-Huelsbergen-Table-1.pdf)

**Inside One Lean Kernel Call · reviewed expanded edition.** The 46-page study reconstructs declaration-level attribution, the parsing transient and the acceleration inside one call. It includes the mathematical proof argument, six new plots, and a matched follow-up design. [PDF](../records/provider-declaration-logging/expanded-edition/FM06-Inside-One-Lean-Kernel-Call-Expanded.pdf) · [TeX](../records/provider-declaration-logging/expanded-edition/FM06-Inside-One-Lean-Kernel-Call-Expanded.tex) · [Reproducibility ZIP](../records/provider-declaration-logging/expanded-edition/FM06-Inside-One-Lean-Kernel-Call-Expanded-Reproducibility.zip)

**Inside One Lean Kernel Call · original three-page brief.** The provider diagnostic identifies the declaration active during 23.15 GiB of resident growth. [PDF supplement](../records/provider-declaration-logging/FM06-Inside-One-Lean-Kernel-Call.pdf) · [Editable TeX](../records/provider-declaration-logging/FM06-Inside-One-Lean-Kernel-Call.tex) · [Reproducibility ZIP](../records/provider-declaration-logging/FM06-Provider-Trace-Reproducibility.zip).

**The Finite Proof and the Open Premise · Arb certificate edition.** Section 17.1 examines a computer-assisted ERH argument for the sharp coprime-witness coefficient, with equality at modulus 3. Table 1 of the Theorem 3 note gives 36 rigorous interval lower bounds. The least exceeds 4.08. Proposition 1 awaits independent specialist review. Two implementations agreed byte for byte through ten million. The finite computation found four omitted records in Bach and Huelsbergen’s Table 1. All 23 printed values were reproduced at their own moduli. [166-page report](connected-edition-bach-companion/FM06-The-Finite-Proof-and-the-Open-Premise-Bach-Companion.pdf) · [Editable TeX](connected-edition-bach-companion/FM06-The-Finite-Proof-and-the-Open-Premise-Bach-Companion.tex) · [Theorem 3 note](connected-edition-bach-companion/Bach-Theorem-3.pdf) · [1993 table note](connected-edition-bach-companion/Bach-Huelsbergen-Table-1.pdf) · [Reproducibility ZIP](connected-edition-bach-companion/FM06-Bach-Companion-Reproducibility.zip) · [Verification receipt](connected-edition-bach-companion/Verification.json) · [Standalone companion replay](connected-edition-bach-companion/Bach-Certificate-Replay.zip) · [Fresh extraction checks](connected-edition-bach-companion/extracted-zip-replays.json)

**The Finite Proof and the Open Premise · cutoff and paging edition.** Chapter 13 counts all 4,185,541 integers from 2 through 2⁶⁴ where taking the floor after one nearest-binary64 rounding adds a base. A separate integer-arithmetic program verified the interval boundaries. Chapter 11 analyzes 422 observations over 3.51 hours of the Bach–Miller replay. Stock Lean spent 74.89% of its process CPU time in system mode during that window and stopped without a verdict. [Read the 160-page PDF](connected-edition-cutoff-and-paging/FM06-The-Finite-Proof-and-the-Open-Premise-Cutoff-and-Paging.pdf) · [Editable TeX](connected-edition-cutoff-and-paging/FM06-The-Finite-Proof-and-the-Open-Premise-Cutoff-and-Paging.tex) · [Reproducibility ZIP](connected-edition-cutoff-and-paging/FM06-Cutoff-and-Paging-Reproducibility.zip) · [Verification receipt](connected-edition-cutoff-and-paging/Verification.json)

To reproduce the cutoff and paging edition, extract its ZIP and run `python3 -B verify.py --numbers --build` from the extracted directory. The included README lists the LuaLaTeX and font requirements.

**The Finite Proof and the Open Premise, evidence review.** Correctness of the terminating Miller reference follows from two separately checked results with a matched Bach premise. The linked 62,119,065,622-byte stream still awaits a full kernel verdict. The report covers the three cutoff examples, Mac module hashes and pointwise fallback counts. Its Iowa analysis identifies two growth rates in stock Lean, about 11 and 56–57 MiB per CPU second, and a simultaneous resident-plus-swapped footprint of 344.34 GiB for Bach–Miller. [PDF](connected-edition-evidence-review/FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable TeX](connected-edition-evidence-review/FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility ZIP](connected-edition-evidence-review/FM06-Evidence-Review-Reproducibility.zip) · [Historical application package](connected-edition-closed-primality/FM06-Closed-Primality-Reproducibility.zip) · [Checker results](connected-edition-closed-primality/replay/receipts/outcomes.json)

Earlier evidence-review edition, deposited 5 December 2026. [Zenodo v1](https://doi.org/10.5281/zenodo.24862574) · [alphaXiv](https://www.alphaxiv.org/abs/2612.finite-proof-open-premise-dirichlet-grh-consequences) · [Public file verification](connected-edition-evidence-review/PUBLICATION-RECEIPT.json).

For the earlier evidence-review ZIP, run `shasum -a 256 -c SHA256SUMS` and `python3 connected-edition-evidence-review/build.py` with the TeX packages listed in the source. Add `--verify-copy` to build a second time from a clean source copy and compare both PDF digests. The memory analysis, recorded inputs and sensitivity checks are under `connected-edition-evidence-review/evidence/runaway/` in the ZIP. The ZIP also includes the cutoff and fallback reproduction script. The historical full proof streams are held separately.

**The Finite Proof and the Open Premise, on-demand Iowa edition.** The operator stopped stock Lean after sustained paging and before a kernel verdict, then reassigned the same VM to the Bach and Miller applications. The discharged FM-06 Bach and Miller proofs appear together in an export containing exactly the three standard axioms. Source-built con-ron accepted this stream. The two-checker criterion remains open. Full verified con-ron comparison also justified both named Mathlib challenges against that complete solution. Both kernels accepted the concrete subgroup, coefficient and Miller witness controls. Chapters 12–14 cover the executable Miller arithmetic, all cutoff transitions through 2^64 and the proof of termination for an unbounded exact reference. [PDF](connected-edition-iowa-standard/FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable TeX](connected-edition-iowa-standard/FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility ZIP](connected-edition-iowa-standard/FM06-On-Demand-Iowa-Reproducibility.zip)

**The Finite Proof and the Open Premise, solo stock-replay edition.** Chapter 10 follows the attempt to check the preserved full-provider export with stock Lean. The stock Lean checker started on the archived export. Observation ended before a kernel verdict was established. [PDF](connected-edition-iowa-solo/FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable TeX](connected-edition-iowa-solo/FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility ZIP](connected-edition-iowa-solo/FM06-Solo-Stock-Replay-Reproducibility.zip) · [Checker and inventory evidence](connected-edition-iowa-solo/Solo-evidence.json) The preceding Iowa edition remains available below.

**The Finite Proof and the Open Premise, Iowa edition.** Chapter 9 follows the complete export of the Dirichlet nonvanishing provider, documents the resources each checker used, and distinguishes their verdicts from the open application-level obligations. [PDF](connected-edition-iowa/FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable TeX](connected-edition-iowa/FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility ZIP](connected-edition-iowa/FM06-Iowa-Connected-Edition-Reproducibility.zip) · [Checker results](connected-edition-iowa/Iowa-evidence.json)

**The Finite Proof and the Open Premise** is the connected research edition of 3 December 2026. Eight chapters explain how the original fifteen finite certificates enter the conditional Bach and Miller results, why the nonvanishing premise requires its own verification, and what the sixteen Linux attempts established. [PDF](connected-edition/FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable TeX](connected-edition/FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility ZIP](connected-edition/FM06-The-Finite-Proof-and-the-Open-Premise-Reproducibility.zip) · [Run inventory](connected-edition/linux-run-inventory.csv)

The chronological technical report is [From Finite Certification to the Dirichlet Provider](#from-finite-certification-to-the-dirichlet-provider). It covers W02 and includes the preceding W03 study as historical context. The table below lists the first five PDF and LuaLaTeX pairs released on 1 December 2026. They preserve the reported mathematical and verification results. Their custody and replay sections point to the public source materials and checker receipts.

| Edition | Primary coverage | PDF | Editable source |
|---|---|---|---|
| From Source Pins to Finite Certificates | Chunks 0–14 baseline and chunk 0 pilots | [PDF](FM06-From-Source-Pins-to-Finite-Certificates.pdf) | [TeX](FM06-From-Source-Pins-to-Finite-Certificates.tex) |
| The First Complete Chunk | Chunk 12 | [PDF](FM06-The-First-Complete-Chunk.pdf) | [TeX](FM06-The-First-Complete-Chunk.tex) |
| Thirteen Intervals to the Analytic Tail | Chunk 14 | [PDF](FM06-Thirteen-Intervals-to-the-Analytic-Tail.pdf) | [TeX](FM06-Thirteen-Intervals-to-the-Analytic-Tail.tex) |
| Bridging the Finite Range | Chunk 13 | [PDF](FM06-Bridging-the-Finite-Range.pdf) | [TeX](FM06-Bridging-the-Finite-Range.tex) |
| Two Exceptional Moduli | Chunk 11 | [PDF](FM06-Two-Exceptional-Moduli.pdf) | [TeX](FM06-Two-Exceptional-Moduli.tex) |

The final finite checkpoint is [The Last Three Finite Schedules](../records/remaining/REPORT.md). Earlier closures are recorded in the [chunk 0](../records/chunk0/REPORT.md), [chunks 5–10](../records/lower/REPORT.md), and [chunk 4](../records/chunk4/REPORT.md) technical reports.

To render an edition, run LuaLaTeX from this directory with the [original Nous logo](Nous%20Black.png) beside the source. Repeat until the table of contents stabilizes. [Build and evidence guide](../reproduction/README.md)

## Full academic reports for chunks 4–10

| Report | Primary coverage | Numbered body pages | PDF | LuaLaTeX | Reproducibility package |
|---|---|---:|---|---|---|
| One Sieve, Many Schedules | Chunks 5–10 | 32 | [PDF](FM06-One-Sieve-Many-Schedules.pdf) | [TeX](FM06-One-Sieve-Many-Schedules.tex) | [ZIP](FM06-One-Sieve-Many-Schedules.zip) |
| Smaller Moduli, Larger Witness Sets | Chunk 4 | 31 | [PDF](FM06-Smaller-Moduli-Larger-Witness-Sets.pdf) | [TeX](FM06-Smaller-Moduli-Larger-Witness-Sets.tex) | [ZIP](FM06-Smaller-Moduli-Larger-Witness-Sets.zip) |

The [verification manifest](academic-editions.json) records the page counts and file identities.

## Full academic reports for chunk 0

| Report | Primary coverage | Numbered body pages | PDF | LuaLaTeX | Reproducibility package |
|---|---|---:|---|---|---|
| The Singleton Boundary | Chunk 0, [3, 1024) | 31 | [PDF](FM06-The-Singleton-Boundary.pdf) | [TeX](FM06-The-Singleton-Boundary.tex) | [ZIP](FM06-The-Singleton-Boundary.zip) |
| From Singleton Budgets to Prime-Power Certificates | Chunk 0, full [3, 131072) closure and conditional axiom audit | 49 | [PDF](FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf) | [TeX](FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.tex) | [ZIP](FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.zip) |

Both packages include the checked sources, checker receipts and the original logo. Regenerating the main CRT construction directly from the extracted package reproduced the checked Lean files and budget data byte for byte. [Technical record](../records/chunk0/REPORT.md) · [Reproduction commands](../records/chunk0/REPRODUCTION.md) · [Edition verification manifest](academic-editions.json)

The preceding edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 10,245. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/2c4215eb1df607090b82242010e28517c36de248/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

The preceding edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 16,389. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/63ad3d1e93f3eb6694501693b21a5635f35a8226/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

An earlier edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 24,580. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/c42e34a4de12600e459a7dceff5ee33704a8526d/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

An earlier edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 32,803. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/eb9d4a6daba55e47c01b1f2b253f51eb13ad8b37/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

An earlier edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 49,169. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/dba832cc0ef838c76e6e135ce4200e046ebfeeb1/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

An earlier edition of *From Singleton Budgets to Prime-Power Certificates* covers the checkpoint through 65,595. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/cb1df9be2267611acaec8a876db0c1bd05954763/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

The scientific exposition revision documents the same verified checkpoint through 98,385. [Earlier edition](https://github.com/nousentllc/riemann-hypothesis/blob/c901791e81fae40d40f1aeec54bedb5cad6dac88/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf) · [Reproducible census and receipt audit](../records/chunk0/audit_checkpoint.py)

The earlier scientific edition covers the checkpoint through 98,385 and the then-disjoint family. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/76b5eb5c17258c9baa6c052e2f61a2584e1ab068/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf)

The preceding edition of *From Singleton Budgets to Prime-Power Certificates* covers the linked prefix through 126,539. [Archived PDF](https://github.com/nousentllc/riemann-hypothesis/blob/5c3e7fe1eca69732ad39715c00aefa29f3326d26/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.pdf) · [Archived package](https://github.com/nousentllc/riemann-hypothesis/blob/5c3e7fe1eca69732ad39715c00aefa29f3326d26/research/uriel/experiments/fm06-dirichlet-grh/reports/FM06-From-Singleton-Budgets-to-Prime-Power-Certificates.zip)

## The Last Three Finite Schedules

This 37-page body covers chunks 1–3
and the removal of the last three native computation axioms from
conditional Bach and Miller. The technical record includes the
combined export evidence.

The expanded edition also measures the pinned GRH provider's module dependencies and checks the premise used by both conditional theorems. [Provider-interface record](../records/remaining/provider-interface/README.md)

[PDF](FM06-The-Last-Three-Finite-Schedules.pdf) · [Editable LuaLaTeX](FM06-The-Last-Three-Finite-Schedules.tex) · [Reproducibility ZIP](FM06-The-Last-Three-Finite-Schedules.zip) · [Technical record](../records/remaining/REPORT.md)

## From Finite Certification to the Dirichlet Provider

**Full-provider Linux edition, December 3, 2026.** Sections 49–52 describe the exact theorem, the full-cache restore route, the matched mapping-limit control and the measured runner outcomes. [PDF](../linux-bounded-results/full-provider/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/full-provider/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/full-provider/FM06-Full-Provider-Linux-Replay.zip)

**Joint 25-declaration edition, December 3, 2026.** Sections 46–48 describe the joint input manifest, the two kernel checks and the resource measurements. [PDF](../linux-bounded-results/joint-25/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/joint-25/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/joint-25/FM06-Joint-25-Linux-Replay.zip)

**Bounded group 09 edition, December 2, 2026.** Sections 43–45 explain the weighted extension theorem, the measured replay against group 08 and the completed coverage of the selected declarations. [PDF](../linux-bounded-results/bounded-09/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-09/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-09/FM06-Bounded-09-Linux-Replay.zip)

**Bounded group 08 edition, December 2, 2026.** Sections 40–42 explain the mixed declaration types, the Serre comparison proof and the measured replay against group 07. [PDF](../linux-bounded-results/bounded-08/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-08/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-08/FM06-Bounded-08-Linux-Replay.zip)

**Bounded group 07 edition, December 2, 2026.** Sections 37–39 explain torsion enumeration, the dimension-one section result and the resource comparison with group 06. [PDF](../linux-bounded-results/bounded-07/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-07/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-07/FM06-Bounded-07-Linux-Replay.zip)

**Bounded group 06 edition, December 2, 2026.** Sections 34–36 explain the proof of Chow form existence, the conditional nef volume formula, the non-klt divisor definition and the resource comparison with group 05. [PDF](../linux-bounded-results/bounded-06/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-06/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-06/FM06-Bounded-06-Linux-Replay.zip)

**Bounded group 05 edition, December 2, 2026.** Sections 31–33 explain the finite-coefficient cohomology result, the reciprocity map and its Frobenius convention, and the resource comparison with group 04. [PDF](../linux-bounded-results/bounded-05/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-05/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-05/FM06-Bounded-05-Linux-Replay.zip)

**Bounded group 04 edition, December 2, 2026.** Sections 28–30 explain the congruence theorem, its use of degree-one Chebotarev, and resource use compared with group 03. [PDF](../linux-bounded-results/bounded-04/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-04/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-04/FM06-Bounded-04-Linux-Replay.zip)

**Bounded group 03 edition, December 2, 2026.** Sections 25–27 describe the coefficient implication, the two Chebotarev statements and the measured comparison with group 02. [PDF](../linux-bounded-results/bounded-03/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-03/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-03/FM06-Bounded-03-Linux-Replay.zip)

**Bounded provider groups edition, December 2, 2026.** Sections 22–24 compare the three-theorem group with the earlier two-theorem Linux replay. The paper includes the W02 provider experiments and the preceding W03 finite study. [PDF](../linux-bounded-results/bounded-02/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../linux-bounded-results/bounded-02/paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](../linux-bounded-results/bounded-02/FM06-Bounded-02-Linux-Replay.zip)

**Coverage.** W02 two independently checked provider theorems, matched storage controls and the original-wrapper import study, followed by the historical W03 closure covering chunks 1–3 and the 15-chunk join. [PDF](FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable LuaLaTeX](FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproducibility ZIP](FM06-From-Finite-Certification-to-the-Dirichlet-Provider.zip) · [Evidence](../records/provider-replay/README.md)
