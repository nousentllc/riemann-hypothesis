# Abelian variety torsion and principal polarisation on Linux

Both export checkers accepted frozen group `bounded-07`. Stock Lean accepted the stream and verified con-ron accepted 89,671 declarations. The export is 1,135,913,807 bytes, with SHA-256 `d5e84b00ba4bfb0e70bac3ef543c1ca80df9ca9f1043fec3f4efce9f317a9b62`. The stream audit identified both theorem records and their proof values. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47033922329/job/144005268461)

For an abelian variety of dimension $g$ over an algebraically closed field and a natural number $n$ with nonzero image in that field, the first theorem counts $n^{2g}$ points killed by multiplication by $n$. The second theorem gives dimension one for the section module in the provider's principal polarisation statement. Every nonzero section spans that module. The source closures have 343 and 376 provider modules and share 264, for a union of 455. Groups 06 and 07 share 201 hash-identical provider archive records.

## Matched comparison with bounded-06

| Timed stage | 06 wall s | 07 wall s | 06 peak GiB | 07 peak GiB | 06 sampled FDs | 07 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 3.003 | 2.253 | 7.26 | 7.25 | 12 | 11 |
| Export | 38.034 | 46.790 | 7.88 | 8.06 | 12 | 11 |
| Stock Lean checker | 250.226 | 438.174 | 1.35 | 2.73 | 12 | 12 |
| Verified con-ron | 145.132 | 166.888 | 2.00 | 2.76 | 4 | 4 |

| Resource | bounded-06 | bounded-07 |
|---|---:|---:|
| Full driver, wall seconds | 564.131 | 752.469 |
| Export and both checkers, wall seconds | 433.392 | 651.852 |
| Highest measured process RSS, GiB | 7.88 | 8.06 |
| Peak increase in occupied disk, GiB | 11.81 | 12.18 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 80,437 | 89,671 |

Both GitHub jobs used the same replay driver, Lean 4.36.0 binaries, stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 06 used runner image `20261129.29.1` and group 07 used `20261122.23.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–07 cover 20 of 25 names. Including the independently checked Linnik theorem gives 21 distinct names with terminal evidence. The 21 checked declarations comprise 20 theorem roots and one definition root. The next scheduled group is `bounded-08`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 37–39 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-07-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the exact executed driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `e916250d70578dd077d89f8cd60e19cf969c1d0c`. It restores hash-pinned inputs, rebuilds both source files, matches the complete target readback, regenerates and audits the two-root stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
