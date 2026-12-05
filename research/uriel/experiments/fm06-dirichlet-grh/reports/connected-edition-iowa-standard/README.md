# The Finite Proof and the Open Premise, on-demand Iowa edition

Source-built con-ron accepted all 1,758,793 declarations in the two-root Bach and Miller proof. The entire stream contains exactly the three standard axioms. The Mac reconstructed the complete stream with the same SHA-256. Stock Lean was running at 2026-12-05T06:42:51.504177+00:00. The VM and disk were active at this checkpoint.

The operator stopped stock Lean after sustained paging and before a kernel verdict, then reassigned the same VM to the Bach and Miller applications. Chapter 11 connects the preserved provider, the stock Linux replay, and the separate Bach and Miller application experiment. Chapters 9 and 10 document the earlier concurrent and preempted runs.

Chapters 12 and 13 connect the Miller loop to its executable Lean reference. At the odd input 96,685,482,341,217 the floating-point cutoff would omit base 2,074. The shipped Python adapter and Lean reference return 2,074. All 3,935 integer cutoff levels through 2^64 were bracketed, and both proof kernels accepted the finite-precision results. Chapter 14 constructs a separate terminating exact-cutoff reference and proves its output for every input at least two. [Sources, results and replay instructions](replay/executable-miller/README.md)

[Technical report](FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable LuaLaTeX source](FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility archive](FM06-On-Demand-Iowa-Reproducibility.zip) · [Provider evidence](replay/provider-result.json) · [Measurements](replay/on-demand-observations.csv)

## Reproduction

The earlier connected edition is preserved at Git commit `9a06fb97e91e8b0edceaf3176740167e0646e9b0`. The full stream has 61,614,167,571 bytes and SHA-256 `d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88`. The stock checker command is `leanchecker --from-export provider.ndjson`, using Lean 4.36.0, one Lean thread, and `MIMALLOC_GENERIC_COLLECT=1000000`. The solo-runner tarball contains the guest replay driver, pinned binary identities and the positive control. The provider stream can be recovered from the exact upstream revisions described in Chapter 9. The archived proof data themselves are private.

The application sources identify the selected upstream and replacement statements separately. The control modules take the nonvanishing proposition as an argument. The joint export selects all four roots. The two-root export selects `FM06.ProviderReplay.bach` and `FM06.ProviderReplay.miller`. Its receipts are under `replay/applications/three-axiom/`. Each verdict refers to one stream digest. The application memory CSV gives one row per observed worker per sample. Host memory and swap fields repeat when two workers were present. The process state T marks a suspended worker. The on-demand measurements CSV is indexed by elapsed hours from checker launch. The file offset counts bytes read. It does not measure the fraction of kernel replay completed.

To build the PDF, install the LuaLaTeX packages used by the source, including xurl. Run `python3 build.py --verify-copy` with LuaHBTeX 1.24.0. The base edition supplies all figure assets in the archive.
