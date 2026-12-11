# Beyond Random Generation

**v0.3.1 author review copy, 10 December 2026.** The prespecified cutoff-97 observation is 394 incidences. The frozen pooled and magnitude-stratified forecasts reproduce at 317.7929 and 366.4485. The independently implemented signed-radicand census reconstructs the complete finite prefix. The freeze was local to the original study. Historical character reuse and the outcomes of both exploratory weighting comparisons are detailed in [the issue and evidence register](referee/ISSUES.md).

## Build and check

Unpack the source-and-evidence ZIP and enter its top-level directory. Python 3.11+ and pdfLaTeX with Latin Modern and the packages in source/preamble-w0810.tex are required. The locked build compares the engine and 158 installed input hashes, including the format and font map. Another TeX installation can render a comparison copy with --allow-different-tex. The exact compiler and final diagnostics are in verification-v031/build.json. System binaries and TeX distribution are external dependencies.

```sh
sha256sum -c SHA256SUMS
sha256sum -c evidence/prospective/FREEZE-SHA256SUMS
python3 build.py --output /tmp/fm06-w0810-build
```

The main editable file is source/w0810.tex. The source tree includes tables and all three figures. The supplement includes original code and evidence, the historical W10 material, retained earlier validation results and the new review. Duplicate replay copies of the frozen 455,389-row prefix can be regenerated. See [referee/REPRODUCE.md](referee/REPRODUCE.md) for the full original and independent census commands, software versions and expectations. For the Batch 2 comparison, the pinned script is also present in referee/checks/independent_transport_batch2.py.

This candidate incorporates original research, attributed sources and historical readbacks under their applicable terms. Rights and license for a new public deposit await author confirmation. Publisher PDFs are cited externally. The SHA-256 manifest covers the editable and evidentiary payload. The accompanying release manifest identifies the separately supplied PDF.
