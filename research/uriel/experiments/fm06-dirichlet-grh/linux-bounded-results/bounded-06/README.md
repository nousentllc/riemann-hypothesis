# Arithmetic geometry on Linux: Chow forms, nef volume and the non-klt divisor statement

Both export checkers accepted frozen group `bounded-06`. Stock Lean accepted the stream and verified con-ron accepted 80,437 declarations. The export is 740,202,043 bytes, with SHA-256 `3f63075d43b5eb86703b36670027f33541cfe0c00ad03611d09f1a0e2bf6c1e5`. The stream audit identified the two theorem proofs and the body of the proposition definition. Lean reported `propext`, `Classical.choice` and `Quot.sound`. [Terminal GitHub job and log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/47030961200/job/143995411581)

The Chow form result establishes existence and uniqueness up to a nonzero scalar under the pinned hypotheses. The nef volume theorem derives the volume identity from a supplied arithmetic Hilbert–Samuel statement. The third root, `IsolatedNonKltDivisor`, has type `Prop`. The checkers verified its definition body. Proving that proposition requires a separate inhabiting declaration. The three source closures have 316, 323 and 387 provider modules. Their union has 415 modules, with 239 common to all three. The group 05 and 06 provider archive manifests are disjoint. Lean and Mathlib are pinned separately.

## Matched comparison with bounded-05

| Timed stage | 05 wall s | 06 wall s | 05 peak GiB | 06 peak GiB | 05 sampled FDs | 06 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Readback | 2.503 | 3.003 | 7.23 | 7.26 | 12 | 12 |
| Export | 47.547 | 38.034 | 7.95 | 7.88 | 11 | 12 |
| Stock Lean checker | 349.603 | 250.226 | 1.62 | 1.35 | 12 | 12 |
| Verified con-ron | 178.429 | 145.132 | 2.77 | 2.00 | 4 | 4 |

| Resource | bounded-05 | bounded-06 |
|---|---:|---:|
| Full driver, wall seconds | 668.483 | 564.131 |
| Export and both checkers, wall seconds | 575.579 | 433.392 |
| Highest measured process RSS, GiB | 7.95 | 7.88 |
| Peak increase in occupied disk, GiB | 12.05 | 11.81 |
| Soft / hard descriptor limits | 65,536 / 65,536 | 65,536 / 65,536 |
| con-ron declarations | 106,163 | 80,437 |

The GitHub jobs ran the same Lean 4.36.0 compiler, checker binaries, invocations and measurement code. Group 06 extends the stream audit to recognize the selected definition, and percent-encodes Unicode source paths. The expanded audit contributes to full-driver time outside the timed checker runs. They used stock `leanchecker --from-export` and `con-ron --verified --jobs=2`. Group 05 used runner image `20261129.29.1` and group 06 used `20261129.29.1`. The comparison gives recorded CPU times and stage peaks. RSS is the maximum resident set for the timed child. Disk use is the largest observed reduction in available space over the working volume, sampled every 0.5 seconds. The process descriptor counts were observed every 0.25 seconds when readable. Counts are lower bounds. The logs retain the denied observations. The whole-run timings include preparation, source builds, readback, inspection and both checker runs.

The scheduled prefix and groups 01–06 cover 18 of 25 names. Including the independently checked Linnik theorem gives 19 distinct names with terminal evidence. The 19 checked declarations comprise 18 theorem roots and one definition root. The next scheduled group is `bounded-07`. The full provider and its Bach and Miller consumers remain open.

## Report and reproducibility

Sections 34–36 of the [updated report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf) cover this replay. The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-06-Linux-Replay.zip) preserve the reported result. The ZIP contains both raw GitHub logs, the exact executed driver, frozen schedule and inputs, prior receipt, audit program, PDF, TeX and build verification.

To audit offline, extract the ZIP and run from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
python3 audit_controls.py
shasum -a 256 -c SHA256SUMS
```

For a fresh online run, replay the linked workflow at `9f92d264971fd69ed97ce50ec7a8c419dd4ca221`. It restores hash-pinned inputs, rebuilds all three source files, matches the complete target readback, regenerates and audits the three-root stream, and records both terminal checker verdicts. The input manifest pins provider revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. Rebuild the PDF in the paper directory with `python3 build_tex.py --verify-copy` and LuaLaTeX with the packages named in the source.
