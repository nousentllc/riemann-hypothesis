# Third-party sources and preserved notices

This bundle retains small Lean/Mathlib source extracts and serialized proof declarations, plus selected source-build provenance from con-ron. The new proof streams use Lean 4.35.0 and, for the real aggregation packet, Mathlib at the revision below. Complete toolchains, native checker executables and dependency caches are not redistributed here.

| Upstream work | Exact revision | Retained license |
|---|---|---|
| Lean, Lean FRO and Lean contributors | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | `licenses/Lean-Apache-2.0.txt` |
| Mathlib, Mathlib contributors | `56a005855ea17e0b0958f73ec801ae140b0a1679` | `licenses/Mathlib-Apache-2.0.txt` |
| con-ron, upstream contributors | `27711c4d1d27fbde2db91f499705f6bb8f504dde` | `licenses/con-ron-Apache-2.0.txt` |

The license files were read from the indicated upstream revisions. `licenses/SOURCES.json` records their repository paths, Git blob identities, URLs, byte lengths and SHA-256 values. The con-ron `Cargo.toml`, `Cargo.lock`, README and commit marker under `replay/million/source-built-custody/` are preserved provenance extracts; they are not a bundled checker implementation or executable.

The separately preserved Miller/exporter correction packets retain their original project licenses and Lean/Mathlib attribution files, including the different revisions used by those experiments. Those notices remain applicable to their respective material. No package-level description replaces upstream terms or grants a different license to third-party contributions.

The new analytic, numerical, formal and packaging sources are distinguishable by their paths and release version. New sources and generated proof objects are not represented as untouched upstream files. Exact file identities and origin groups are recorded in the top-level curation inventory.
