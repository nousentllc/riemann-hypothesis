# Nadel vanishing statement, arithmetic heights and holomorphic sections on Linux

Both export checkers accepted frozen group `bounded-08`. Stock Lean accepted the stream and verified con-ron accepted 94,520 declarations. The export is 941,007,949 bytes, with SHA-256 `b026927269cf2de68a403d80806730d7d04bc37eefb62abf4550ead747585eba`. The stream audit identified both theorem proofs and the body of the proposition definition. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47036071093/job/144012462669)

The `NadelVanishingPair` root is a proposition definition. Checking its body supplies no proof of vanishing. The height projection theorem extracts the projection formula from a supplied `CycleHeights` proof. The Serre comparison proves that complex evaluation bijects algebraic sections with the specified holomorphic sections for a smooth projective scheme and a line bundle. The three provider closures have 387, 398 and 439 modules. Their union has 483 modules, including 357 common to all three. Groups 07 and 08 share 207 hash-identical provider archive records.

## Matched comparison with bounded-07

| Timed stage | 07 wall s | 08 wall s | 07 peak GiB | 08 peak GiB | 07 sampled FDs | 08 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 2.253 | 2.752 | 7.25 | 7.29 | 11 | 12 |
| Export | 46.790 | 32.775 | 8.06 | 7.95 | 11 | 12 |
| Stock Lean checker | 438.174 | 296.223 | 2.73 | 1.49 | 12 | 12 |
| Verified con-ron | 166.888 | 116.847 | 2.76 | 2.49 | 4 | 4 |

| Resource | bounded-07 | bounded-08 |
|---|---:|---:|
| Full driver, wall seconds | 752.469 | 561.013 |
| Export and both checkers, wall seconds | 651.852 | 445.845 |
| Highest measured process RSS, GiB | 8.06 | 7.95 |
| Peak increase in occupied disk, GiB | 12.18 | 12.04 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 89,671 | 94,520 |

Both GitHub jobs used the same replay driver, Lean 4.36.0 binaries, stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 07 used runner image `20261122.23.1` and group 08 used `20261122.23.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–08 cover 23 of 25 names. Including the independently checked Linnik theorem gives 24 distinct names with terminal evidence. The 24 checked declarations comprise 22 theorem roots and two definition roots. The next scheduled group is `bounded-09`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 40–42 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-08-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the exact executed driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `7bc9c93bd0e9087790a758ffb80ec52fd3fc93ca`. It restores hash-pinned inputs, rebuilds all three source files, matches the complete target readback, regenerates and audits the three-root stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
