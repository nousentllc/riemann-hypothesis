# Two-provider replay on GitHub Linux

On December 2, 2026, a standard GitHub-hosted Ubuntu 24.04 x86-64 runner rebuilt the defining source files for `GlobalTheory.LogDerOneProof.logDerOne_holds` and `UpperTheory.Lit.linnik`. It reproduced the Mac export byte for byte. Stock Lean accepted the export. Verified con-ron accepted 80,338 declarations with two jobs. Both named proofs use `propext`, `Classical.choice` and `Quot.sound`. [Successful job and console log](https://github.com/nousentllc/riemann-hypothesis/actions/runs/46985702343/job/143838678955)

| Timed stage | Mac wall seconds | Linux wall seconds | Mac peak resident GiB | Linux peak resident GiB |
|---|---:|---:|---:|---:|
| Compile log-derivative source | 123.005 | 3.503 | 1.61 | 4.93 |
| Compile Linnik source | 160.128 | 6.506 | 1.65 | 5.15 |
| Read back both declarations | 283.053 | 3.003 | 1.83 | 7.23 |
| Export | 625.504 | 34.279 | 1.90 | 7.87 |
| Stock Lean checker | 386.735 | 145.400 | 0.82 | 1.34 |
| Verified con-ron | 359.656 | 92.080 | 1.09 | 1.89 |

The export and two checker stages totaled 271.759 s on Linux and 1,371.895 s on the Mac. Including dependency setup, stream inspection and all compilation, the Linux replay driver took 387.025 s. The runner exposed four logical CPUs and 15.61 GiB of RAM. Its filesystem had 84.77 GiB available at the start and a sampled minimum of 72.95 GiB, an 11.82 GiB reduction. The working directory allocated 10.69 GiB after setup. The exact export length was 731,120,730 bytes. Its SHA-256 was `c12f5a331819683dba47332e7fef1a04571cc673f15d3862269d61006dd24d69`.

Linux reported soft and hard limits of 65,536 open files per process. The monitor sampled up to 12 descriptors. Access to the process descriptor directory was restricted during part of each stage, so these counts are lower bounds. A separate Mac observation recorded a soft limit of 1,048,575 and a kernel per-process limit of 92,160. Per-stage Mac descriptor counts and disk peaks were unavailable. The maximum resident set is per process. Neither machine's timings isolate the effects of architecture, host load and filesystem cache.

The first Linux attempt stopped during descriptor observation after restoring its dependencies. The retry retained unavailable measurements as such and ran the same mathematical inputs. The online job emits the file hashes, exact readback, stream identity, terminal checker verdicts, timing and resource records. The logs and both attempt dispositions are preserved in the reproducibility ZIP. [First attempt](https://github.com/nousentllc/riemann-hypothesis/actions/runs/46985236753/job/143837034009) · [Executed workflow and inputs](https://github.com/nousentllc/riemann-hypothesis/tree/aae1aef7e3382cb9e6775b97381a5b1c733117ca/research/uriel/experiments/fm06-dirichlet-grh/linux-runner-pilot)

The new results are in sections 19–21 of the [technical report](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.pdf). The [editable TeX](paper/FM06-From-Finite-Certification-to-the-Dirichlet-Provider.tex) and [machine-readable comparison](comparison.json) accompany the paper.

## Reproduction

Extract the ZIP and run the following from its root. The command reads both hosts' saved receipts and reproduces the comparison without downloading the full proof stream.

```sh
python3 compare.py linux-success.log --job https://github.com/nousentllc/riemann-hypothesis/actions/runs/46985702343/job/143838678955 --commit aae1aef7e3382cb9e6775b97381a5b1c733117ca --output reproduced.json
cmp reproduced.json comparison.json
shasum -a 256 -c SHA256SUMS
```

For a fresh online execution, rerun the linked job at the recorded commit. Its workflow fetches the two pilot files by commit SHA, verifies the official Linux release archive, checks the exact Mathlib and dependency commits, and verifies each selected provider archive and source file by SHA-256. The provider revision is `507a75d91d131d627b380df4e32f6e9fb21dd067`, the Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Lean 4.36.0 is at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The script rebuilds the two owners against 492 selected provider modules and the pinned Mathlib cache. Hashes of the actual Linux binaries are in the success log and comparison.

The PDF and editable LuaLaTeX source extend the public FM-06 provider paper with three sections on this experiment. To rebuild the PDF, use the bundled logo and run `python3 build_tex.py --verify-copy` from the paper directory with a LuaLaTeX installation containing the packages named in the source. The typesetting and experiment have independent checks.

The full provider's peak memory, descriptor demand and export size remain open. The two-root result supports running the next bounded group on the same runner class before committing to server capacity.
