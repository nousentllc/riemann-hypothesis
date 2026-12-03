# Chevalley’s congruence theorem for number-field units on Linux

Both export checkers accepted frozen group `bounded-04`. Stock Lean accepted the stream and verified con-ron accepted 88,661 declarations. The export is 806,658,443 bytes, with SHA-256 `72e830962432915faecb7b29e97e5b35e2e1b1f2d1165b3b3f9786e31b5e58a7`. The stream audit identified the requested theorem and its proof value. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47009891143/job/143924699616)

For every number field and every pair of positive integers $m,b$, the theorem supplies a positive integer $a$ coprime to $b$. Every unit congruent to one modulo $a$ in the ring of integers is an $m$-th power of a unit. The same $a$ works for every such unit. The proof calls the degree-one Chebotarev theorem from group 03. The frozen groups share 269 identical provider-module archive records. Eight of group 04's 277 modules are new relative to group 03. [Statement](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology%E2%82%82/ChevalleyUnits.lean) · [Proof](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChevalleyUnits.lean)

## Matched comparison with bounded-03

| Timed stage | 03 wall s | 04 wall s | 03 peak GiB | 04 peak GiB | 03 sampled FDs | 04 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 3.003 | 2.253 | 7.16 | 7.11 | 12 | 12 |
| Export | 32.778 | 35.285 | 7.79 | 7.75 | 12 | 12 |
| Stock Lean checker | 224.204 | 189.432 | 1.37 | 1.35 | 12 | 12 |
| Verified con-ron | 119.864 | 111.604 | 2.23 | 2.09 | 4 | 4 |

| Resource | bounded-03 | bounded-04 |
|---|---:|---:|
| Full driver, wall seconds | 500.926 | 425.903 |
| Export and both checkers, wall seconds | 376.846 | 336.321 |
| Highest measured process RSS, GiB | 7.79 | 7.75 |
| Peak increase in occupied disk, GiB | 11.81 | 11.72 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 93,016 | 88,661 |

The GitHub jobs ran the same driver, Lean 4.36.0 compiler and checker binaries. They used stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 03 used runner image `20261122.23.1` and group 04 used `20261122.23.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–04 cover 13 of 25 names. Including the independently checked Linnik theorem gives 14 distinct names with terminal evidence. The next scheduled group is `bounded-05`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 28–30 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-04-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the unchanged driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `270c5cf7605a27939eee7aa58a3b68c35caea8f5`. It restores hash-pinned inputs, rebuilds the Chevalley source file, matches the complete target readback, regenerates and audits the single-root proof stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
