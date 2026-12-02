# Bhatt–Scholze coefficients and degree-one Chebotarev on Linux

Both export checkers accepted frozen group `bounded-03`. Stock Lean accepted the stream and verified con-ron accepted 93,016 declarations. The export is 847,680,759 bytes, with SHA-256 `92d60bf097be36372216cfdff842a8463f6551c770b796bcd87739a73d890517`. The stream audit found three theorem records, each with its own type and proof value. All three reported the same standard axiom set: `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/46990461192/job/143855752551)

The group uses two source files and 348 distinct provider modules. Lean checked `GlobalTheory.bhattScholze_coeff` as an implication from the integral statement to the crystalline-lattices statement. The other two names, `GlobalTheory.Published.cheb_holds` and `GlobalTheory.Published.chebotarevDegreeOne'`, occur in the same source file. The former follows from the latter through the provider's equivalence. The exact type and axiom readbacks matched the frozen reference.

## Matched comparison with bounded-02

| Timed stage | 02 wall s | 03 wall s | 02 peak GiB | 03 peak GiB | 02 sampled FDs | 03 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 3.253 | 3.003 | 7.15 | 7.16 | 12 | 12 |
| Export | 48.539 | 32.778 | 7.78 | 7.79 | 12 | 12 |
| Stock Lean checker | 263.978 | 224.204 | 1.40 | 1.37 | 12 | 12 |
| Verified con-ron | 139.115 | 119.864 | 2.26 | 2.23 | 4 | 4 |

| Resource | bounded-02 | bounded-03 |
|---|---:|---:|
| Full driver, wall seconds | 560.071 | 500.926 |
| Export and both checkers, wall seconds | 451.632 | 376.846 |
| Highest measured process RSS, GiB | 7.78 | 7.79 |
| Peak increase in occupied disk, GiB | 11.79 | 11.81 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 92,187 | 93,016 |

The GitHub jobs ran the same driver, Lean 4.36.0 compiler and checker binaries. They used stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. The runner image revisions differed. Group 02 used `20261129.29.1` and group 03 used `20261122.23.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–03 cover 12 of 25 names. Including the independently checked Linnik theorem gives 13 distinct names with terminal evidence. The next scheduled group is `bounded-04`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 25–27 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-03-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the unchanged driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `50f30de2dcbd2ebb94269ef19e28cb377848787b`. It restores hash-pinned inputs, rebuilds both source owners, matches the complete target readback, regenerates and audits the joint proof stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
