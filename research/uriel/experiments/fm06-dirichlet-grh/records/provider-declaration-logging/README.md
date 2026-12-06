# Provider declaration logging on the Iowa 128 GiB replay

[Expanded technical report, 46 pages](expanded-edition/FM06-Inside-One-Lean-Kernel-Call-Expanded.pdf) · [Reproducibility files and source](expanded-edition/README.md)

Lean remained in one call to `GlobalTheory.CompanionTheory.SegFine2.not_isSubquotient_dec` while RSS grew from 66.69 to 89.84 GiB. The operator stopped the diagnostic after it captured both growth phases. [Named outcome, plot and evidence](REPORT.md)

## Preserved interim observation

Interim observation through 2026-12-06 00:53:48 UTC (5 December, 7:53 p.m. Eastern). The worker had accumulated 7,149.64 CPU seconds. Its sampled resident set was 66.65 GiB, with zero swap and zero cumulative major faults. The samples record event-file offsets before and after each memory observation. The prior provider trial had already entered its steep growth phase by this point in process CPU time. The timing illustrates why identifying a declaration requires its entry and return events on the same run.

The input SHA-256 is `d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88`. The worker was an instrumented driver calling the installed Lean 4.36.0 kernel. This checkpoint contains no full-stream acceptance verdict. The original two-kernel status is summarized in the report. The final trace is recorded separately when available.
