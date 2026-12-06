# The Finite Proof and the Open Premise, on-demand Iowa edition

Levent Alpöge supplied the formal Dirichlet nonvanishing development through its pinned community port. The upstream LLS, Ankeny and Miller projects supply the conditional reductions. FM-06 contributes the finite certificates, the explicit composition and its verification records. Cinna Davis shared her own related Git finding with this investigation.

Source-built con-ron accepted all 1,758,793 declarations in the two-root Bach and Miller proof. The entire stream contains exactly the three standard axioms. The Mac reconstructed the complete stream with the same SHA-256. At the approved handoff the operator stopped the paging stock checker before a kernel verdict and reassigned the VM to full comparison. The final resource inventory is recorded in Chapter 11. In a second run, source-built con-ron checked the entire proof against the independently written Mathlib specifications. It justified both named conclusions in 30.66 minutes at 41.93 GiB peak RSS. [Full comparison receipt](replay/mathlib-challenge/cloud-exact-verdict.json).

The operator stopped stock Lean after sustained paging and before a kernel verdict, then reassigned the same VM to the Bach and Miller applications. Chapter 11 connects the preserved provider, the stock Linux replay, and the separate Bach and Miller application experiment. Chapters 9 and 10 document the earlier concurrent and preempted runs.

Chapters 12 and 13 connect the Miller loop to its executable Lean reference. At the odd input 96,685,482,341,217 the floating-point cutoff would omit base 2,074. The shipped Python adapter and Lean reference return 2,074. All 3,935 integer cutoff levels through 2^64 were bracketed, and both proof kernels accepted the finite-precision results. Chapter 14 constructs a separate terminating exact-cutoff reference and proves its output for every input at least two. [Sources, results and replay instructions](replay/executable-miller/README.md)

Sutherland’s stock Lean checker used 82.6 GiB peak resident memory on the earlier five-theorem export in both runs. His verification page gives no CPU model, installed RAM, host OS specification or total core count for the checker machines. Single-threaded elapsed time was 48 h 03 min 08 s by default and 9 h 07 min 51 s with the allocator setting. [Source measurements and log hashes](replay/mathlib-challenge/sutherland-stock.json) · [MIT verification page](https://math.mit.edu/~drew/grh/)

Chapter 15 gives the Mathlib-only challenge for both bounds, the separate closed and conditional comparison records, and the independent formulations. Its concrete controls include the proper subgroup hypothesis, two coefficient counterexamples, and the Miller witnesses for 2047 and 5,455,590,801. [Challenge sources and receipts](replay/mathlib-challenge/README.md)

Chapter 11 compares the Iowa and MIT memory measurements and examines three possible explanations for the gap. The separate exporter experiment fixes the root, compiled inputs, allocator setting and stock checker. It preserves the exact writer-source comparison as well as the measured stages of the experiment. [Exporter comparison](replay/matched-export/README.md)

[Technical report](FM06-The-Finite-Proof-and-the-Open-Premise.pdf) · [Editable LuaLaTeX source](FM06-The-Finite-Proof-and-the-Open-Premise.tex) · [Reproducibility archive](FM06-On-Demand-Iowa-Reproducibility.zip) · [Provider evidence](replay/provider-result.json) · [Measurements](replay/on-demand-observations.csv)

## Reproduction

The earlier connected edition is preserved at Git commit `9a06fb97e91e8b0edceaf3176740167e0646e9b0`. The full stream has 61,614,167,571 bytes and SHA-256 `d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88`. The stock checker command is `leanchecker --from-export provider.ndjson`, using Lean 4.36.0, one Lean thread, and `MIMALLOC_GENERIC_COLLECT=1000000`. The solo-runner tarball contains the guest replay driver, pinned binary identities and the positive control. The provider stream can be recovered from the exact upstream revisions described in Chapter 9. The archived proof data themselves are private.

The application sources identify the selected upstream and replacement statements separately. The control modules take the nonvanishing proposition as an argument. The joint export selects all four roots. The two-root export selects `FM06.ProviderReplay.bach` and `FM06.ProviderReplay.miller`. Its receipts are under `replay/applications/three-axiom/`. Each verdict refers to one stream digest. The application memory CSV gives one row per observed worker per sample. Host memory and swap fields repeat when two workers were present. The process state T marks a suspended worker. The on-demand measurements CSV is indexed by elapsed hours from checker launch. The file offset counts bytes read. It does not measure the fraction of kernel replay completed.

### Application-memory target labels

The target column identifies the solution stream opened by each checker. Five con-ron samples on 5 December 2026 lacked an input name in the original CSV. The checkout assigns those samples by matching their worker name, timestamp and cumulative CPU time to the run receipts.

| PID | Samples (UTC) | Solution stream and evidence |
| --- | --- | --- |
| 56934 | Four, 00:40:29–00:43:33 | The four-root proof-only run read `applications.ndjson`. The sampled CPU times track the elapsed seconds since launch, derived from the recorded end time and wall duration. [Command and timing](replay/applications/receipts/conron.json) |
| 97073 | One, 08:39:30 | The compare-mode run opened `challenge.ndjson` and the solution `three-axiom.ndjson`. Its 20.50 CPU seconds fall between the comparison service's adjacent con-ron readings of 11.20 and 42.18 seconds. [Launch command](replay/mathlib-challenge/cloud-exact-started.json) · [Service samples](replay/mathlib-challenge/cloud-exact-samples.jsonl) |

For proof-only con-ron statistics on the two-root stream, select PID 63805. PID 97073 belongs to the separate statement comparison. The five edits affect only the target field. The edition ZIP preserves its original CSV and internal checksums. Its original CSV SHA-256 is `09ef28768b9bf121634a30061a43cc902b8424cef12e7a0ccb37a86ebfdaddd1`. The adjacent checkout manifests identify the corrected file.

To build the PDF, install the LuaLaTeX packages used by the source, including xurl. Run `python3 build.py --verify-copy` with LuaHBTeX 1.24.0. The base edition supplies all figure assets in the archive.
