# The Finite Proof and the Open Premise, solo stock-replay edition

The observation window ended with the isolated stock attempt still lacking an observed affirmative judgment. Its last measured state bounds the completed computation. The source-built independent checker remains the sole implementation with a verified acceptance in this comparison. Google Cloud preempted the solo VM after the same full provider stream had started stock replay. The last retained checkpoint showed 781.311 seconds of replay. The stock judgment is still open.

The PDF and standalone editable LuaLaTeX source preserve Chapters 1–9. Chapter 10 examines the solo stock replay. The [archived Iowa edition](https://github.com/nousentllc/riemann-hypothesis/tree/23e84e7828e07be3e90e4b5b653bc45353b00d57/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition-iowa) is pinned to commit `23e84e7828e07be3e90e4b5b653bc45353b00d57`.

Run `python3 replay/verify_receipts.py` at the top of the extracted ZIP to verify its evidence. Run `python3 build.py` with LuaLaTeX installed to regenerate the PDF. Use `python3 build.py --verify-copy` to compare independent local compilations. The logo and figures are included beside their source document. SHA-256 checksums cover each supplied input and the typeset report.

## Repeating the Linux process observations

The [guest probe](replay/solo/sample_faults_guest.py) is the source used on the experiment. On a Linux host using the service layout documented in the runner archive, copy the probe to the unprivileged `fm06transfer` account. As that account, run `python3 -B sample_faults_guest.py >> samples.ndjson` once for each observation. The historical sampler requested a snapshot approximately every 45 seconds during replay. Each row records its actual UTC time, boot and process identity, process and thread CPU counters, faults, host paging activity and service memory statistics. Keep original raw samples private if their identifiers concern your host.

After copying your own raw observations to an analysis machine, run `python3 -B replay/solo/summarize_fault_samples.py samples.ndjson` to reconstruct the observed process window. For this edition, [Solo-evidence.json](Solo-evidence.json) contains the shareable measurements and separate local transport markers. Its process_sampler.rows array reports whole-process CPU ticks, minor and major faults, host paging counters and UTC sample times. The public receipt verifier recomputes the registered windows directly from those rows and the [frozen protocol](replay/solo/window-protocol.json).
