# Local cohomological finiteness and global Artin reciprocity on Linux

Both export checkers accepted frozen group `bounded-05`. Stock Lean accepted the stream and verified con-ron accepted 106,163 declarations. The export is 1,064,327,517 bytes, with SHA-256 `3b8cace35d76480b7c444e20fa2cebf576cfc36c534dc9b2d572a53a12268e54`. The stream audit identified both requested theorems, each with its type and proof value. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47026969958/job/143982154919)

The local theorem establishes finiteness in degrees 0, 1 and 2 and a subsingleton in each degree at least 3 for the specified finite, discrete modules with continuous Galois action. The global theorem provides an idèle reciprocity map for each number field and algebraic closure. Its uniformizer condition uses inverse Frobenius in the abelianization. The two source closures contain 292 and 303 provider modules, of which 105 are shared. Their 490-module union shares eleven identical archive records with group 04. [Local statement](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Formalism/GaloisCohomology/LocalTateDualityK.lean) · [Global statement](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms%E2%82%82/ExistsUniqueHcharOfFiniteOrder.lean)

## Matched comparison with bounded-04

| Timed stage | 04 wall s | 05 wall s | 04 peak GiB | 05 peak GiB | 04 sampled FDs | 05 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 2.253 | 2.503 | 7.11 | 7.23 | 12 | 12 |
| Export | 35.285 | 47.547 | 7.75 | 7.95 | 12 | 11 |
| Stock Lean checker | 189.432 | 349.603 | 1.35 | 1.62 | 12 | 12 |
| Verified con-ron | 111.604 | 178.429 | 2.09 | 2.77 | 4 | 4 |

| Resource | bounded-04 | bounded-05 |
|---|---:|---:|
| Full driver, wall seconds | 425.903 | 668.483 |
| Export and both checkers, wall seconds | 336.321 | 575.579 |
| Highest measured process RSS, GiB | 7.75 | 7.95 |
| Peak increase in occupied disk, GiB | 11.72 | 12.05 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 88,661 | 106,163 |

The GitHub jobs ran the same driver, Lean 4.36.0 compiler and checker binaries. They used stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 04 used runner image `20261122.23.1` and group 05 used `20261129.29.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–05 cover 15 of 25 names. Including the independently checked Linnik theorem gives 16 distinct names with terminal evidence. The next scheduled group is `bounded-06`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 31–33 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-05-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the unchanged driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `d854c3ce98991ca22a50a96f2b67312f844c8b35`. It restores hash-pinned inputs, rebuilds both theorem source files, matches the complete target readback, regenerates and audits the two-root proof stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
