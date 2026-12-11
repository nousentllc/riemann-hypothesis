# W08/W10 referee reproduction record

The commands below run from the W08/W10 supplement root. Use a fresh scratch directory for RUN. The 2026-12-11 execution used GNU/Linux x86-64, GCC 14.2.0, CPython 3.12.16 and NumPy 2.3.5. The new control does not depend on the archived wheel, the old predictor or SciPy. The public comparison requires the pinned Batch 2 script. Source and checks in this directory are for the v0.3.1 audit, independent of the original freeze.

```bash
mkdir RUN
sha256sum -c evidence/prospective/FREEZE-SHA256SUMS
python3 -B checks/replay_review.py --output RUN/replay --alternate-wheel
python3 -B checks/review_statistics.py --output RUN/exact --small-census RUN/replay/small/census-summary.csv
python3 -B checks/replay_legacy_transport.py --output RUN/legacy
g++ -O3 -std=c++17 -Wall -Wextra -pedantic referee/checks/radicand_support.cpp -o RUN/radicands
RUN/radicands 3000000000 > RUN/cumulative-prefix.csv
python3 -B referee/checks/independent_census.py RUN/cumulative-prefix.csv . RUN/independent-census.json
python3 -B referee/checks/rank_controls.py > RUN/rank-controls.json
```

The 547,657-row cumulative CSV (header additional) had SHA-256 4706369fad83702aa62f155ddd1cbe9909a391b08a5660356d95fa7e5adc7505. No archived prefix or risks are inputs to the C++ sweep. The Python stage takes the full-cap sweep output, fits hazards from the raw support, and reads frozen files for comparison. Only fitted hazards, prefix costs and magnitude decades enter the prediction function; future signs enter the separate true-count reconstruction. The emitted JSON retains exact expectations, their binary64 renderings, observed totals and subgroup projections. The script compares the complete frozen support pairwise and rejects a pre-existing output file.

The archived replay wrote warning messages for two single-line if clauses in the frozen C++ (lines 44 and 54, misleading indentation). They match the prior source semantics; the independent C++ compiled cleanly under -Wall -Wextra -pedantic. Both wheels returned identical aggregate output. Fresh run receipts are retained under referee/results, and original freeze evidence is immutable. Timings are environment-specific and provide no computational speedup claim.

## Batch 2 reconciliation

The earlier review and code are available at pinned commit e25c9a05237f5002a32a49641aee9496d1220193 in the public [Batch 2 directory](https://github.com/nousentllc/riemann-hypothesis/tree/e25c9a05237f5002a32a49641aee9496d1220193/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/reviews/batch2-2026-12-10). Fetch the file named independent_transport.py from that revision, check its SHA-256 and run it as follows. The supplement includes the pinned transport.json and the fresh output. Their only difference is elapsed wall time.

```bash
sha256sum RUN/independent_transport.py referee/results/batch2/transport.json
python3 -B RUN/independent_transport.py . > RUN/batch2-rerun.json
python3 -B referee/checks/compare_reviews.py RUN/independent-census.json RUN/exact \
  referee/results/batch2/transport.json RUN/batch2-rerun.json
```

| Item | SHA-256 |
|---|---|
| Batch 2 independent_transport.py | 0907dde9f8544b72ff6fdaf777e0cd8cdb3a12779787986613f87587ba4a7ff2 |
| Batch 2 transport.json | 73a5aa7cfd69745005c6494274ac600f0639bcb2d760a5e3e471f33d7a75c230 |
| Batch 2 REVIEW.md | ee0cdf91076e50c88c6a8ea0f5a1dbaa6bbd7264bb2c19fdfc68be43c4f85257 |

The final comparison checks equality of 48 exact fractions from the prior rational evaluator (16 total and 32 subgroup benchmarks). It compares 48 floating-point forecasts from Batch 2 across four endpoints, three support groups and four models; the largest difference from the new exact rational was 1.60125e-6 incidences. It checks all corresponding integer observations. The hybrid aggregates a different model on each of the two subgroups. Exact rational results for all six model variants and the hybrid are retained in independent-census.json. The final adjudication of the primary result is independent of including either exploratory alternative.

## Complete current commands and checks

The actual original compiler commands, status codes, per-stage times, environment versions, six-file freeze verification, five byte-identical output comparisons and 45-row historical transport check appear under referee/results. The archived runner's original-replay-runs.json records log paths relative to its own scratch replay directory. In this compact handoff those logs are under original-replay-logs/. The 9.96-second radicand sweep and CPython outputs refer to this host. The original v0.3.0 verification directories remain separate.
