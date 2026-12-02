# From Finite Certification to the Dirichlet Provider

## Two independently checked source builds

At provider commit `507a75d91d131d627b380df4e32f6e9fb21dd067`, we rebuilt the owner files for `GlobalTheory.LogDerOneProof.logDerOne_holds` and `UpperTheory.Lit.linnik`. The joint export uses only `propext`, `Classical.choice` and `Quot.sound`. Stock Lean accepted the 731,120,730-byte file in 386.735 seconds. Verified con-ron accepted 80,338 declarations in 359.656 seconds. The stream SHA-256 is `c12f5a331819683dba47332e7fef1a04571cc673f15d3862269d61006dd24d69`. The manuscript gives the precise hypotheses and the meanings of the logarithmic derivative and least-prime statements. [Exact types, logs and resource measurements](evidence/fresh-checkers)

The source-directory and repository-root builds used the same pinned sources and compiler. The complete target types agreed for both settings. The repository-root build reproduced all six cached compiled file parts byte for byte. The independently checked export uses the source-directory build, whose private helper names differed. [Source comparison](evidence/source-build-control.json)

## A control for missing proof names

Both kernels accepted a two-theorem export and a 772-byte prefix containing the first theorem alone. A scan of the requested names detected the absent second body. Removing five bytes inside the last record instead produced exit 1 from Lean and exit 3 from con-ron. These observations motivate recording the full requested scope alongside every verifier verdict. [Three streams and six replay records](evidence/coverage-control) · [Control source](ExportCoverageControl.lean)

## Scope of this edition

The 25 selected provider declarations resolved in Lean. That combined export still awaited terminal checker results at this edition's cutoff. The original Bach and Miller wrapper still stopped during provider import in the 12,126-module probe. The full provider-linked applications remain open. The earlier [W03 finite investigation](../remaining/REPORT.md) covers all 15 original schedules and the conditional consumers. [25-name readback](evidence/checkers/readback.log) · [Wrapper diagnostic](evidence/source-order-prefix.json)

The named academic report contains 14 new numbered provider-study pages and 37 pages from the preceding finite-certification edition. [PDF](../../reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) · [Editable TeX](../../reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) · [Reproduction package](../../reports/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.zip) · [Commands and inputs](REPRODUCE.md)
