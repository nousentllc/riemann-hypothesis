# Weighted L² extension and complete selected-declaration coverage

Both export checkers accepted frozen group `bounded-09`. Stock Lean accepted the stream and verified con-ron accepted 65,336 declarations. The export is 557,873,375 bytes, with SHA-256 `cdbc07566455ea22bdc464db6dc0efed8a9b4a675213305ed527ae763e92705a`. The stream audit identified the selected theorem and its proof value. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47038270529/job/144019865161)

The `GlobalTheory.l2ExtensionLogCanonical'` theorem supplies a section matching arbitrary values on a finite, nondegenerate common zero set under the atlas, curvature and normalization hypotheses of the provider. The quantitative bound weights the norm by the logarithmic potential and bounds its integral by a residue sum. Group 09 uses 409 provider modules and shares 33 hash-identical archive records with group 08.

## Matched comparison with bounded-08

| Timed stage | 08 wall s | 09 wall s | 08 peak GiB | 09 peak GiB | 08 sampled FDs | 09 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 2.752 | 2.252 | 7.29 | 7.11 | 12 | 12 |
| Export | 32.775 | 24.022 | 7.95 | 7.39 | 12 | 12 |
| Stock Lean checker | 296.223 | 100.090 | 1.49 | 0.91 | 12 | 12 |
| Verified con-ron | 116.847 | 68.050 | 2.49 | 1.49 | 4 | 4 |

| Resource | bounded-08 | bounded-09 |
|---|---:|---:|
| Full driver, wall seconds | 561.013 | 276.250 |
| Export and both checkers, wall seconds | 445.845 | 192.162 |
| Highest measured process RSS, GiB | 7.95 | 7.39 |
| Peak increase in occupied disk, GiB | 12.04 | 11.44 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 94,520 | 65,336 |

Both GitHub jobs used the same replay driver, Lean 4.36.0 binaries, stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 08 used runner image `20261122.23.1` and group 09 used `20261129.29.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–09 cover 24 of 25 names. Including the independently checked Linnik theorem gives all 25 distinct names with terminal evidence. The 25 checked declarations comprise 23 theorem roots and two definition roots. Group 10 is already covered by the separate Linnik pilot. No joint 25-root stream was produced. The full provider and its Bach and Miller consumers remain open.

The Linnik pilot was a separate two-root stream. The offline audit rechecks its terminal verdicts, the Linnik proof record, and the stream digest. It also verifies the historical receipt hashes and matches each named declaration and root kind to the frozen schedule. The inventory in the comparison JSON points to the corresponding files in the reproducibility ZIP. [Linnik pilot](https://github.com/nousentllc/riemann-hypothesis/actions/runs/46985702343/job/143838678955)

## Report and reproducibility

Sections 43–45 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-09-Linux-Replay.zip) preserve the reported result. The ZIP contains the raw logs for groups 08 and 09 and the separate Linnik pilot, the exact executed driver, schedule and inputs, historical receipts, audit program, and report and build verification files.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `0d9e32985acab2ff269b8f859c979a0a2d440dc0`. It restores hash-pinned inputs, rebuilds the selected source file, matches the complete target readback, regenerates and audits the single-root stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
