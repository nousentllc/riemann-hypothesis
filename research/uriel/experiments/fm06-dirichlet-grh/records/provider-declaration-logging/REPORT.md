# Inside one Lean kernel call

[Typeset diagnostic supplement](FM06-Inside-One-Lean-Kernel-Call.pdf) · [Editable TeX](FM06-Inside-One-Lean-Kernel-Call.tex)

## Declaration identified on the Dirichlet provider replay

The instrumented Lean 4.36.0 kernel entered `GlobalTheory.CompanionTheory.SegFine2.not_isSubquotient_dec` and remained in its call to `Kernel.Environment.addDeclCore` as measured resident memory grew from 66.69 to 89.84 GiB. The increase was 23.15 GiB across 1,594.42 process CPU seconds. Every one of the 798 observations in this interval had identical event-file offsets before and after sampling. The last flushed event at byte 62,022,017 was the entry for this single theorem. The validated event sequence contains 304,622 completed declaration-group calls before it and no return from this call. [Pinned source, lines 96–120](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetSegmentLengthTwo.lean#L96-L120)

The theorem concerns representations associated with a segment of length two. Its proof supposes a subquotient relation and compares scalar actions through central characters to derive a contradiction. This locates a concrete proof term for further study. The trace does not resolve which subexpression, conversion, allocation site or retained structure consumed the memory.

![Resident memory against cumulative process CPU time; the shaded interval is the named call.](provider-rss.png)

## Input and method

The diagnostic read the preserved 61,614,167,571-byte provider stream for `LFunction_ne_zero_of_half_lt_re`. The guest verified its SHA-256 as `d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88` before launch. The probe records a flushed JSON entry immediately before the installed kernel call and a matching return after success. A separate process samples Linux process CPU, RSS, swap, cumulative major faults and host available memory approximately every two seconds. It brackets each observation with two reads of the event-file size. The raw event and sample files were copied from the guest and both copies checked by SHA-256.

The on-demand AMD EPYC 7B13 guest had four virtual CPUs, 128 GiB configured memory and zero swap. The process used a single Lean worker with `MIMALLOC_GENERIC_COLLECT=1000000`. On a small positive fixture, both stock Lean and the instrumented driver accepted and exited 0. Both rejected the deliberately invalid fixture and exited 1. The published stock checker executable was used for the controls; the large stream was replayed by the diagnostic executable.

| Observation | Value |
|---|---:|
| Uninterrupted named call, first paired CPU sample | 7,695.79 s |
| Last paired CPU sample in the same call | 9,290.21 s |
| Total samples, including parsing | 4,645 |
| Resident memory, maximum sampled | 89.84 GiB |
| Process swap, maximum sampled | 0 bytes |
| Cumulative major faults, maximum sampled | 0 |
| Entry / exit groups at the supervised stop | 304,623 / 304,622 |

The operator sent SIGTERM at 2026-12-06T01:29:30.345568+00:00 once the rapid growth had been captured; RSS at the signal was 89.89 GiB. The supervisor recorded “checker exited” at 2026-12-06T01:29:31.075587+00:00 (UTC), with return code -15. The protocol permitted stopping after an informative transition. Its fallback thresholds were RSS at or above 105 GiB or less than 11 GiB available to the host, with a separate 12,600 CPU-second observation limit. Stopping the diagnostic left the theorem and full stream without a kernel verdict from this run. An earlier independent con-ron replay accepted the complete provider stream.

## Where the memory changed

The elapsed CPU landmarks from the earlier provider replay were 5914 s and 6665 s, with fitted slopes 10.49 and 55.98 MiB per CPU second. That run lacked declaration markers. This run carried markers, used a different CPU and sampled the rise only until the supervised stop. Its result identifies what happened on this run. Attribution to the earlier uninstrumented provider stream or the separate Bach–Miller stream is a hypothesis to test.

The fit minimizes squared residuals for a flat plateau and two increasing straight segments, starting after 4,000 process CPU seconds. Their intersections must fall between the adjacent retained observations at each split. The three sample spacings describe fit sensitivity and are analyses of one run. Every fitted switch to fast growth falls inside the named call. The fitted start of slow growth spans 7,682.2 to 7,683.9 CPU seconds. The first directly observed sample inside the call is at 7,695.79 seconds. The flat-line intersections thus precede that sample by 11.9–13.6 seconds. These extrapolated times cannot date kernel entry; the event trace measures entry directly.

| Nominal sample spacing (CPU s) | Ramp at CPU s | Slow MiB/CPU s | Switch at CPU s | Fast MiB/CPU s | RMS residual (GiB) |
|---:|---:|---:|---:|---:|---:|
| 10 | 7683.0 | 7.09 | 8870.9 | 36.69 | 0.191 |
| 20 | 7683.9 | 7.11 | 8872.0 | 36.72 | 0.188 |
| 30 | 7682.2 | 7.08 | 8868.2 | 36.50 | 0.192 |

An earlier, smaller rise while checking `GlobalTheory.SecLimit.existsUnique_sec_of_isBas_lemma` returned toward the preceding plateau. A single high-water mark would have attributed the sustained growth to the wrong theorem. Declaration-group entry and return events distinguish the two observations.

## Evidence and next test

The event log SHA-256 is `3c4b13262152f9a603f287a4c9c052756282a7b704410ab9ec341ad145ce4629`. The raw samples SHA-256 is `ea2e4b88523d9fa21817448b7d6c2ed3922e602acf91096571b88ba8d375aa19`. The evidence includes the last seven events through the theorem entry, the paired sample series, validated event counts, transition fits, and the instrumented Lean source. The complete original guest log set and its hash manifest are retained in the local diagnostic archive. [Event sequence](event-order.json) · [Declaration result](declaration-result.json) · [Source-order context](entry-context.ndjson) · [Paired samples](samples.csv) · [Phase fits](phase-fits.json)

Run `python3 -B replay_public.py` from this directory to repeat the three fits and the pairing of all 798 samples with the final entry context. The full private archive additionally supports checking the entire raw event sequence.

A discriminating next experiment would export this theorem with its transitive dependencies on the same pins, then replay that smaller stream under stock Lean and con-ron separately. A matched export ending just before the theorem would measure the part attributable to the preceding environment. These are prospective controls. This experiment supplies no grounds to reject the mathematical theorem or recommend a particular allocator or kernel change.
