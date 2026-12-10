# W14D.10 — Exact streamed import resource gate

<!-- WAVE_A_ROUTING -->
## Terminal prefix acceptance

Run [48490641827](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48490641827), job 148960396225, passed all three requested prefix joins. The inclusive frontiers are 500001, 1000001 and 2000001 for 5, 10 and 20 batches, all at B=10000000 and cutoff 167. Wall times were 5.32, 6.34 and 11.88 seconds. Peak RSS was 8029476, 8731480 and 10096172 KiB. Full100 remains open. The submission description below retains its earlier status.

Wave A recovery binds each successful attempt to its original job, source and artifact digest. A separate restoration helper supports trusted draft receipts after Actions metadata expires. Retrieval confers no new theorem acceptance.
<!-- END_WAVE_A_ROUTING -->

Production batch 0 was independently retrieved, SHA-256 and every ZIP CRC validated. Compressed archive 218,378,122 bytes; raw compiled imports 925,962,760 bytes (21 .olean files); 10 group roots plus the batch aggregate; kernel aggregate wall 3.71 s, peak 7,536,712 KiB. Actual runner free disk after local compilation 76 GiB. Extrapolation to 100 batches is roughly 90 GB of raw imported modules, not a guaranteed exact size. Straight-line uncompressed full import risks filling the runner.

This experiment avoids changing any proof term, declaration, compiled module, or axiom. Fetch the first 20 successful production batches, check source run and exact job success, every provider ZIP SHA-256, internal manifest, source identity, numerical partition, group verdict, batch verdict and all imported olean hashes. Stream each original module into a temporary Btrfs zstd-compressed filesystem; if mounting is unavailable, the prefix experiment may use ordinary disk, but full100 refuses unsupported compression. Verify exact module bytes through recovery. Compile actual nested 5-, 10-, 20-batch prefix theorems with **fixed cost budget 10M** (the coverage endpoints are ~0.5M, ~1M, ~2M), retaining wall, RSS and physical storage receipts. These are neither the previous B=1M theorem nor the full B=10M theorem.

Full100 mode is included but may be invoked only after all production batches succeed and the prefix resource gate establishes feasibility. It compiles FM06.OddScale.B10000000Y167.completeOdd from the real 100 batch modules and all 2,000 group module dependencies. No proof-body erasure, injected axiom, or hash-only theorem. Independent full serialized replay is a separate obligation; if stock import or proof replay exceeds the available runner, obtain a suitably provisioned runner or redesign verified representation.
