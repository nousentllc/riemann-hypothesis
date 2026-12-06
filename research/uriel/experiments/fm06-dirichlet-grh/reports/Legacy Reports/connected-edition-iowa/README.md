# The Finite Proof and the Open Premise, Iowa edition

Chapter 9 follows the full right-half-plane nonvanishing theorem from the provider readback through export and kernel replay. The reported observation cutoff is 2026-12-04T06:04:35.469000+00:00. The exported proof has 61,614,167,571 bytes and SHA-256 `d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88`. Iowa-evidence.json gives a separate disposition for each checker invocation, identifies the original packet and guest checkpoints, and records local preservation evidence when available.

The preceding eight chapters retain the earlier research record. [Archived connected edition and original reproducibility package](https://github.com/nousentllc/riemann-hypothesis/tree/ccf0af1cee7b1894b3a8feb00ebe67d2e337d5e2/research/uriel/experiments/fm06-dirichlet-grh/reports/connected-edition)

## Checker results at the recorded cutoff

| Checker invocation | Recorded result | Exit | Measured wall seconds | Peak RSS (GiB) |
|---|---|---:|---:|---:|
| Stock Lean | Last seen running before resource deletion (outcome unobserved) | — | — | — |
| Sequential con-ron | No invocation recorded | — | — | — |
| Concurrent con-ron | Declined the named reflexive inductive | 2 | 300.552 | 52.97 |
| Allocator-tuned Lean | Last seen running before resource deletion (outcome unobserved) | — | — | — |
| Source-built con-ron | Accepted the audited stream | 0 | 4,347.325 | 41.87 |

The locally preserved compressed stream is 9,641,778,149 bytes. Full decompression reproduced the original proof digest. The public evidence summary records both identities.

Cloud records show that system-initiated deletion started at 2026-12-04T06:02:01Z and completed at 2026-12-04T06:04:14Z. Later inventories confirmed that the VM and boot disk were absent and the project's snapshot list was empty. The public package includes the zero-byte stock output files from the last observed running state. The last six-second guest observation and the separate operation and inventory times are in the chapter and evidence file.

Chapter 9 records the timed changes to group memory limits and swap on the existing boot disk. The public evidence file includes effective values, swap usage and out-of-memory counters at the retained sampling times. These changes affect interpretation of checker runtimes.

The supplementary nanoda 0.4.17 run uses four workers, a hard three-axiom allowlist and a 92 GiB memory ceiling. The host memory guard stopped it after 7,733.380 s (process exit -15). The lowest sampled host-available memory was 11.70 GiB. It produced no kernel verdict. Its outcome is separate from the requested stock Lean and con-ron comparison. To repeat its logical check with the bundled binary, put the audited provider stream in the current directory and invoke `nanoda_bin replay/nanoda-strict-4.json`.

## Rebuild the PDF

Install LuaLaTeX with the packages named in the TeX preamble, including `xurl`. With Python 3 and the included title image and two figures, run `python3 build.py` from this directory. The script compiles the TeX three times using the archived reproducibility date. The supplied compiled PDF and inputs have checksums in `SHA256SUMS`.

## Run the checker comparison

Use the provider revision, compiler and Mathlib pins recorded in the manuscript. Export the named theorem with `leanexport Main -- LFunction_ne_zero_of_half_lt_re > provider.ndjson`. Compare the length and SHA-256 of the completed file with the values above before interpreting any checker output. Run `leanchecker --from-export provider.ndjson` and `con-ron --verified --jobs=2 provider.ndjson` on that same file. Record the exact executable build, exit code, wall time and full diagnostic or acceptance line for each invocation. For the tuned stock comparison set `MIMALLOC_GENERIC_COLLECT=1000000` and `LEAN_NUM_THREADS=1`. When using a source-built independent checker, retain its exact commit and binary digest. Rehash the input after replay. The scientific summary identifies separately measured implementations and any explicitly observed limitations.

The pinned provider, Mathlib, dependency and cache identities are in `replay/inputs.json`. The earlier [full-provider driver, helper and pin manifest](https://github.com/nousentllc/riemann-hypothesis/tree/ccf0af1cee7b1894b3a8feb00ebe67d2e337d5e2/research/uriel/experiments/fm06-dirichlet-grh/linux-full-provider) document the corresponding runner workflow. The published earlier driver used a different launcher from the dedicated machine. The input manifest and benchmark helper match the public Git blobs.

To reproduce the independent source build, clone the public repository and check out the detached revision below. Verify the printed tree and lockfile digest against the expected values before building. Record the compiler and Cargo versions, binary digest and full output on the run machine.

~~~sh
proof_input="$PWD/provider.ndjson"
sha256sum -- "$proof_input"
git clone https://github.com/leanprover/con-ron.git
cd con-ron
git checkout --detach 3f22699b8fd370f97fa9a784f7df7c5decf8e100
git rev-parse HEAD^{tree}
sha256sum Cargo.lock
cargo build --locked --release --jobs 2 -p con-ron --bin con-ron
sha256sum target/release/con-ron
target/release/con-ron --verified --jobs=2 "$proof_input"
~~~

The expected source tree is `dba3e1c9ff11e7255b9f1b1295c6d850abdff342` and the Cargo.lock SHA-256 is `a19397f28ed3c9f03477d3923f0239ca7b33cc637627434ecaf4363c4473cfb9`. Run `python3 replay/verify_receipts.py` from the edition directory to recheck the pinned identity, exported theorem and axioms, checker-family count and any included terminal stdout and stderr against their digests. Recomputing the logical proof judgments requires the full proof bytes and compatible kernels. The public evidence file permits the reader to check exactly which judgments the report derives from the recorded runs.
