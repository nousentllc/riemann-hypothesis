# Hasse norms, Landherr and Kudla splitting on Linux

Both export checkers accepted the three theorem records in frozen group `bounded-02` on December 2, 2026. Linux rebuilt the three pinned owner files against 410 provider modules and the pinned Mathlib cache. Stock Lean accepted the joint export. Verified con-ron accepted 92,187 declarations. Each theorem's readback matched the prior exact type and reported `propext`, `Classical.choice` and `Quot.sound`. [GitHub job and terminal log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/46988229012/job/143847734627)

The export contains 875,069,526 bytes. Its SHA-256 is `a010770554d52e29bc061ce40c769dc050d511676946c1a88c507bbc3f6caf6b`. The stream audit identified the type and proof-value records for all three names. The two-theorem baseline used a different set of named roots, and its distinct export digest is preserved in the comparison.

## Comparison on the standard Ubuntu x86-64 runner

| Stage | Pilot s | Group 02 s | Pilot peak GiB | Group 02 peak GiB | Pilot sampled FDs | Group 02 sampled FDs |
|---|---:|---:|---:|---:|---:|---:|
| Read back theorem types | 3.003 | 3.253 | 7.23 | 7.15 | 12 | 12 |
| Export | 34.279 | 48.539 | 7.87 | 7.78 | 12 | 12 |
| Stock Lean checker | 145.400 | 263.978 | 1.34 | 1.40 | 12 | 12 |
| Verified con-ron | 92.080 | 139.115 | 1.89 | 2.26 | 4 | 4 |

The timed export and two checkers took 451.632 s in total, compared with 271.759 s. Including checkout, restoration, all owner compilations, readback and stream auditing, the full driver took 560.071 s versus 387.025 s. Peak measured process memory was 7.78 GiB versus 7.87 GiB. Memory is maximum resident set per direct process. Sampling adds up to approximately one 0.25-second polling interval to a stage's wall time.

Free disk on the group runner fell from 84.77 to a sampled minimum of 72.98 GiB. The high-water increase in volume use was 11.79 GiB versus 11.82 GiB. Available space was sampled twice per second. This includes caches outside the project and any other changes on that filesystem.

The inherited soft and hard file limits were 65,536/65,536 for group 02 and 65,536/65,536 for the pilot. The table uses the pilot's sampling rule, which stops counting descriptors after the first access denial for a process. Group 02 also continued sampling when access returned. Both series and the number of readable and denied samples are in the JSON. Sampled counts give lower bounds. These two observations support capacity planning for bounded jobs. They leave full-provider resource requirements open.

## Proof coverage and reproducibility

The scheduled prefix and groups 01 and 02 cover nine of the 25 names. The separate two-theorem pilot also checked Linnik, bringing the number of distinct names with a checker verdict to ten. The full provider and the provider-linked Bach and Miller exports remain open. The next scheduled group is `bounded-03`.

The new experiment is in sections 22–24 of the [PDF report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf). The [editable LuaLaTeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex), [comparison JSON](comparison.json) and [reproducibility ZIP](FM06-Bounded-02-Linux-Replay.zip) contain the exact measurements, inputs and receipts.

For an offline audit, extract the ZIP and run these commands from its root.

```sh
python3 compare.py --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online replay, rerun the linked GitHub job at workflow commit `f367a6de935be502b3c57b6d2ead2adfc6dfea18`. The job pins the Lean 4.36.0 Linux release by SHA-256, checks the dependency revisions and verifies all selected provider archives and owner source files. It rebuilds the three owners in the frozen order, prints theorem types and axioms, exports and audits the three named proof values, and executes the two checkers sequentially. The full export can be regenerated from these inputs. Its digest, length and terminal verdicts are in the package. The TeX source and logo can be rebuilt using `python3 build_tex.py --verify-copy` in the paper directory with LuaLaTeX and the packages named in the manuscript.
