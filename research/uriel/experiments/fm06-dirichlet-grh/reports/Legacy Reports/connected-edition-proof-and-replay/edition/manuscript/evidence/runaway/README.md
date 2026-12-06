# Stock Lean memory on the two Iowa replays

The observations and stop receipts are exact Git blobs from [the cleanup checkpoint](https://github.com/nousentllc/riemann-hypothesis/commit/9f0cd1867fd84225e0431ed808b4d1bcaba5d4e6). The paths and SHA-256 digests appear in `replay-receipt.json`. The two MIT timing logs are linked and hashed in `sutherland-stock.json`.

From this directory run:

```sh
python3 -B audit_memory.py > /tmp/fm06-memory-audit.json
diff -u audit-results.json /tmp/fm06-memory-audit.json
```

Python 3.11 or later suffices. Minor last-digit differences are possible across platforms. The audit also checks six parameters against the nonlinear fit within 0.005 in their native units. It checks the hash of each of the three inputs to that fit. To verify all distributed input and output bytes, check the top-level SHA256SUMS.

The independent fit uses only rows with both memory fields present. It fits each selected group of observations by ordinary least squares, enumerates the divisions between a constant and two rising lines with at least three observations in each piece, retains solutions whose line intersections are interior to their respective sampling gaps, and minimizes the residual sum of squares across those solutions. It repeats the calculation below 150, 175, and 200 GiB. For the simpler model it checks a constant followed by one rising line. Neither search assigns a kernel declaration name. CPU seconds include user and system time. The held quantity is the simultaneous resident plus process-swapped amount. This can include pages held in compressed RAM.

The reviewer supplied `fm06-runaway.zip`. Its seven manifested files verified. The unmodified reviewer script regenerated all 67 result fields with a maximum absolute numerical deviation below 0.000001. The original and regenerated JSON files are `reviewer-fit.json` and `replayed-fit.json`. The original ZIP and script are identified by hash in the replay receipt. Its README and results reference the cleanup inputs. The earlier commit abbreviated in the script's introductory comment predates the cleanup.

In those two JSON files, `parse_end_cpu_s` means a threshold crossing defined by the reviewer script. The sampler made no parse-completion observation there. Also, `final_cpu_s` in the application row and its maximum memory reading come from different samples. The independent audit keeps the final CPU reading, largest paired measurement, and separate handoff receipt distinct. The older wall-clock analysis is preserved one directory up. It records the pre-cleanup hash of the labelled CSV used for that earlier analysis.

The experiment tested the statistical description on existing data. An instrumented full replay, a same-host replay of the original MIT stream and a successful stock kernel verdict on either Iowa stream remain outstanding.
