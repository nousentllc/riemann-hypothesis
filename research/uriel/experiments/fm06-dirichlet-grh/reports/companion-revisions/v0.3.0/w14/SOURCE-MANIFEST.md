# Source manifest — W14 version 0.3.0

The current accepted candidate is commit `c5ae4447953ae134066a84fc8ae36ff696061cf8` in `nousentllc/riemann-hypothesis`, root `research/uriel/experiments/fm06-dirichlet-grh/`. Historical December 9 material stays pinned at `6e47bb2532619acfaf7814e3e7153d6a4c905f36`. The original version 0.2.0 source map is retained under `provenance/v0.2.0/` and is historical, not a replacement for this current mapping.

## Retrieved accepted source and receipt copies

All thirteen files below were read from exact repository commits. Local byte length, SHA-256 and Git blob identities agree. The machine-readable `evidence/accepted-2026-12-10/source-map.json` records all identities. This proves identity of the copied files, not mathematical correctness or a fresh Lean verdict.

| Local file | Immutable source | Git blob |
|---|---|---|
| `FULL100-ACCEPTANCE.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/Wave-B-2026-12-10/full100/FULL100-ACCEPTANCE.json) | `12f68f7161301a7dd64ef5467ce8b165e99d52bd` |
| `finite-adapter-verdict.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Continuation-2026-12-10/receipts/finite/finite-adapter-verdict.json) | `e7cc8afcf6c8e4ff130e5dd65b966ed3553f3970` |
| `FiniteSharpFromOdd.lean` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/ci/w14g3-packed-integration/FiniteSharpFromOdd.lean) | `c84468019f64a8f6ea2b7a12abb15b62b79eea5c` |
| `W09GlobalEnvelope.lean` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-global-envelope/W09GlobalEnvelope.lean) | `4d4ffea0e4d79cc5e390f9c2d2c2096a3c0e937c` |
| `W14WaveBAdapter.lean` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/0fe9efe233b55ebd4b80b565fd34074abd56cda9/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-adapters/W14WaveBAdapter.lean) | `57f68db925ccfd8ff0e50976aab0e1d4bc5e1a37` |
| `W14WaveBFinite.lean` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/0fe9efe233b55ebd4b80b565fd34074abd56cda9/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-adapters/W14WaveBFinite.lean) | `21e5486710cf602bce08b53784f5afe49b504760` |
| `W14WaveBGRHGlobal.lean` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/ci/w14-wave-b-grh-global/W14WaveBGRHGlobal.lean) | `80711b9790015ca057df9444d6945a4b3c0e1ee2` |
| `latest-results.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/results.json) | `6b273526dff20ba6c56f3109a0e68833deae2ab6` |
| `latest-statement-review.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/STATEMENT-REVIEW.json) | `55afe9c34a145cca7d70c044f0491512dfe7c26e` |
| `historical-continuation-inputs.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Continuation-2026-12-10/resultsinputs.json) | `565d219cb468ed705e4128325430670fb70df3d6` |
| `global-kernel-readback.log` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/evidence/grh-instrumented-accepted/selected/kernel.log) | `d956ceae9fbc50fd6ad561145f0de7aafb752d6a` |
| `global-verdict.json` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Explicit-Formula-2026-12-10/evidence/grh-instrumented-accepted/selected/verdict.json) | `e661dff7b2c65cb2b0e861c2465e18acaa7776c0` |
| `current-research-ledger.md` | [Pinned source](https://github.com/nousentllc/riemann-hypothesis/blob/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/RESEARCH-LEDGER.md) | `0116577a12e05b9866dafa0ac408799477cf427e` |

## Current acceptance identities

| Result | Actual source / run | Scope |
|---|---|---|
| Full100 finite assembly | Source `0fe9efe233b55ebd4b80b565fd34074abd56cda9`; run `48514539474` | Actual odd aggregate and finite composition through ten million, cutoff 167. Scientific step accepted; cleanup failed. |
| Actual precise-GRH global join | Source `56fb030e970f21fd4ba0858411f5734726104d45`; run `48646161154` | Three actual inputs and four new conclusions; twelve middle exclusions and precise external GRH remain. |
| Expanded explicit formula | Source `a3ace2f50ba430066ed5b2bd4b496c9091eb10ea`; run `48651132405` | Twelve modules / 32 named roots; includes eleven-root core; no new independent replay. |
| Later two-root replay | Source `e84d764d6a9e6862605325618db32477393b986b`; run `48528340023` | Tail arithmetic and impossibility of strictness at three only. |

The finite result ZIP has 744,955 bytes and SHA-256 `4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad`. This identity is from the verified historical receipt; this revision did not redownload or rebuild its full import closure. The accepted assembly used 2,100 recovered modules representing 89,461,723,864 logical import bytes. The precise global artifact has 53,545,524 bytes and retained SHA-256 `b8fb0bb2221b7c44f618266d72df085d151228edb2c81e49e5bb004b1d56da38`. Selected receipt and source copies are provided; full binary import trees and proof streams are not duplicated.

The copied `historical-continuation-inputs.json` deliberately preserves older statuses. Use it for the older two-root replay and million-domain diagnostic. Current global and analytic status is supplied by `latest-results.json`, the actual global readback and the current ledger. A later current statement does not silently rewrite the historical record.

## Historical mathematical, numerical and benchmark inputs

- The original bibliography and preserved source manifest identify the exact W03 cost report, W07 conductor proof, W11–W14 checker receipts and the six-record reference through 63. No fresh source recompilation is claimed.
- `evidence/records-through-1e11.csv` is the unchanged normalized two-column transcription from the v0.2.0 series, corresponding to the pinned hundred-billion record CSV, Git blob `014f22feaa567015afc04834aa7e68724985e747`. Its local bytes are not asserted to equal that original repository blob. The new consistency audit compares every manuscript row and the published nineteen-record prefix.
- `evidence/records-through-1e9-published.csv` is copied byte-for-byte from the separately released record-table correction source, DOI [10.5281/zenodo.25071866](https://doi.org/10.5281/zenodo.25071866), `data/source-verified-replacement-table.csv`. SHA-256: `d5063f456925b86646c4365fcc8b34a8d55a13c18992b204a21f11399f958387`. Its ancillary fields are not reaudited here; the lineage check uses only `(n,G)`.
- `evidence/stage-b2-trials.csv` is the inherited full 36-trial transcription from run `48389863727`, jobs `148610382830` (cutoff 13) and `148610382525` (cutoff 139). It is a derived transcription, not a signed original log. The fresh audit checks it and the typeset table; it does not execute these Lean timings.
- `checks/odd_rank_stress.cpp` and `evidence/odd-rank-stress.json` are unchanged v0.2.0 inputs. The fresh compiler/run receipt identifies the exact source and output. This is same-code reproduction.
- `evidence/middle-premises.csv` and its TeX table are direct transcriptions of the copied `W09GlobalEnvelope.lean`. Exact rational endpoint comparisons use that source’s retained rational log(3) enclosure; they do not prove the twelve middle exclusions.

## Related exporter packet

The common revision audit recovered 77 original files, 7,393,318 bytes, from source commit `066f7c5169447f0677c83c1c94360ca1e709a952`, tree `647705c2772691ba60096f05d199724c9b7f53b3`, and checked every Git identity. W14 includes selected recovery/reproduction/inventory receipts under `evidence/related-exporter/`. The complete original source, license files, supplied-review attribution and new inventory checker are in the accompanying common bundle. Archived kernel admissions remain archived; no new kernel execution is asserted.

## Current local artifacts and access limits

The package-root `SHA256SUMS` covers every delivered file except itself. It excludes local build/render scratch and executables. Selected baseline manifests are explicitly labeled historical. `evidence/revision-v0.3.0/` contains the fresh arithmetic receipt, consistency audit, build/visual review and package-curation record.

The actual large formal imports, cached modules and proof streams require the pinned repository recovery instructions and appropriate toolchains. Their URLs and hashes identify the accepted artifacts, but artifact access can change. The standalone small check is reproducible from this source supplement; it cannot reproduce the full formal campaign without those external dependencies. Original journal PDFs and private correspondence are not included.
