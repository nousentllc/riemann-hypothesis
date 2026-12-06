# The Finite Proof and the Open Premise

**Archived edition.** [Archived Zenodo v2, 168 pages and 187-file main-paper ZIP](https://doi.org/10.5281/zenodo.24884548). The unpacked “Author review” guide and this edition’s ZIP preserve the December 5 review checkpoint. The [current Git edition](../connected-edition-proof-and-replay/README.md) includes the revised conclusion and the new executable cutoff comparison.

**Conditional Replay and Provider Trace Edition, with the revised Table 1 comparison · December 5, 2026.** The 168-page edition brings together the conditional Bach–Miller verification, the declaration-level stock Lean trace and the record-table comparison in Chapter 17. Bach’s errata credits Steven Finch. Both ten-million computations retain two original records omitted from the errata, `G(2,225,685) = 73` and `G(3,442,296) = 79`.

[168-page paper](edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Table-1-Review.pdf) · [Editable TeX](edition/manuscript/FM06-The-Finite-Proof-and-the-Open-Premise-Table-1-Review.tex) · [Reproducibility ZIP](FM06-Table-1-Review-Reproducibility.zip) · [Table 1 companion](edition/companions/Bach-Huelsbergen-Table-1.pdf)

## What the evidence establishes

- Both export checkers accepted all 15 finite schedules, covering 16,927 original blocks. In a separate 1,010,031,522-byte export, stock Lean matched the conditional Bach and Miller statements to independent Mathlib specifications. Source-built con-ron checked the proof on those same bytes. [Conditional replay receipts](../../../records/conditional-challenge-final/README.md)
- Source-built con-ron accepted the full Dirichlet provider and the separate discharged Bach–Miller pair, and matched both discharged statements to their specifications. The stock Lean runs on the two full exports ended before a verdict. The terminating primality characterization follows by composing two checked results. Both whole-stream verdicts remain open on the linked candidate. [Checker outcomes](edition/manuscript/evidence/provider-trace-edition/)
- The instrumented provider run located the faster rise in resident memory inside `GlobalTheory.CompanionTheory.SegFine2.not_isSubquotient_dec`. The earlier rise began before entry. [Inside One Lean Kernel Call, 46-page companion and measurements](../../../records/provider-declaration-logging/expanded-edition/README.md)
- The 1993 printed table lists 19 candidate records through ten million, the errata lists 15, and the exhaustive sweep gives 17. Four larger printed moduli have individual value checks. The companion on Bach’s Theorem 3 presents a computer-assisted ERH argument at the sharp weak coefficient. Its analytic reduction awaits specialist review. [Record comparison and source identities](edition/manuscript/evidence/table1-errata/) · [Theorem 3 note](edition/companions/Bach-Theorem-3.pdf)

## Reproducing this edition

Extract the ZIP, or open the [unpacked edition](edition/). Run `python3 -B verify.py` to check the manifest and `python3 -B replay_errata.py` to repeat the record comparison. Use `python3 -B verify.py --build` with the documented LuaLaTeX environment to rebuild the revised manuscripts. The [reproduction guide](edition/README.md) describes the longer numerical and compilation checks. The archive identifies historical multi-gigabyte proof streams by their digests.

The [Zenodo evidence-review edition](https://doi.org/10.5281/zenodo.24862574) contains the earlier 151-page paper. The [previous Arb certificate edition](../connected-edition-bach-companion/) and [earlier named reports](../README.md) remain available.
