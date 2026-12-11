# FM-06 evidence custody audit

**Scope:** current FM-06 research/publication packages, recent adversarial and weighted-budget continuations, the preserved Full100 workflow artifact, and the pinned million-domain export. Exact ZIP byte preservation; not new scientific acceptance or a Zenodo deposit. The separate author-review branch remains unchanged.

## Reproduction archive identities

| Original file | Bytes | SHA-256 | ZIP member count |
| --- | ---: | --- | ---: |
| FM06_Companion_Revision_v0.3.0_Source_and_Evidence.zip | 34984034 | `1a79ab1d0db86fad102eecc60092d20d2ca8d2c6b6c64ca04a39c632a4cc9f98` | 660 |
| FM06_W09_Sharp_Bound_v0.4.0_Source_and_Evidence.zip | 53208888 | `93853047e4dfc75e744da9cf8641f8ccd8a079244ce88faf4cf469436f250406` | 994 |
| Binder-Annotation-Fidelity-v1.0.0-Source-and-Evidence.zip | 11064366 | `429b69f6ae41eaeeb2f23bae54735b56c66a0d29290eccbb45b17b520334bdd9` | 189 |
| Exact-Miller-Cutoffs-v1.0.0-Source-and-Evidence.zip | 339734 | `b15120f74cfa86c5ce71cd565303e2296dc9b34608930a13ddcad0705e0e89c4` | 42 |
| Record-Generating-Bounds-v1.0.0-Source-and-Evidence.zip | 373971 | `0bc1dde1e46b8a814c8bc312ca4b4eb06d30aecb6432326d3c765b23c64119df` | 100 |
| FM06_Standalone_Publication_Audit_2026-12-10.zip | 66573 | `2bdc8e9c2877d3c95881b8c7176628fa869d3497d9805669a79a5180c44d1581` | 25 |
| FM06_Companion_Papers_and_Supplements_v0.3.1.zip | 5646242 | `ca40ce9dfd803e55352589281f8c3a60b1bab62483253224e925ddd356196adf` | 7 |
| fm06-wave-b-full100-48514539474-1.zip | 744955 | `4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad` | 71 |
| FM06_Batch2_Adversarial_Review.zip | 13972 | `713d122821723948765743c3d85c91dbf1d0a5c2b3e7148f891319d844503705` | 10 |
| FM06_W09_Weighted_Budget_Continuation.zip | 13602 | `3ca2b78a9396aecfbd0350fa921ffcbb8566a709c8fa213af9f541bc3d6da3bd` | 8 |

All ten archive identities passed local reconstruction from the exact base and new pack bytes. Root SHA-256 inventories also passed for the older companion (659), sharp-bound (993 including curation inventory), binder (188), Miller (41), record bounds (99), publication audit (24), Full100 (70), Batch 2 (9), weighted budget (7), and the two nested Work supplements (124 and 83). The Work outer release wrapper has a release manifest rather than a root SHA256SUMS. ZIP CRC checks passed for all top-level and both nested Work archives. The new pack preserves exact ZIP headers and compressed byte spans; matching previously stored compressed bytes or base members are reused without recompression. Remote readback of the committed tree at `12e8312439e344c60675b36121c19cc3fc337396` matched all 25 existing base parts and 15 new pack parts by path, byte length, and Git blob identity, with no extras or omissions. This is a byte-custody audit, not a full remote redownload or fresh proof replay.

## Other durable dependencies

- Million-domain archive (225,715,427 bytes): [four exact pinned parts and archive receipt](https://github.com/nousentllc/riemann-hypothesis/tree/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Continuation-2026-12-10/evidence/million-export). Remote sizes and blob identities matched the pinned source record; all three later million-domain replay attempts remain incomplete.
- Full100 artifact 16392478080, run 48514539474: recovered before expiration; 70/70 internal manifest entries verified. Exact ZIP is reconstructable in this vault. [Accepted Wave B sources and receipts](https://github.com/nousentllc/riemann-hypothesis/tree/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/Wave-B-2026-12-10/full100).
- [Work v0.3.1 review](https://github.com/nousentllc/riemann-hypothesis/tree/24c6a91b96fd0150ce03f75ac2d1b83f759e38c1/research/uriel/experiments/fm06-dirichlet-grh/reports/companion-revisions/v0.3.1) remains a distinct author-review lineage. Its outer ZIP and embedded supplements are preserved without substituting them for the analytic v0.4.0 manuscripts.
- [Earlier technical study evidence](https://github.com/nousentllc/riemann-hypothesis/tree/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/reports/technical), [W03–W06 versions](https://github.com/nousentllc/riemann-hypothesis/tree/c5ae4447953ae134066a84fc8ae36ff696061cf8/research/uriel/experiments/fm06-dirichlet-grh/bach-huelsbergen/versions), and [historical monograph custody](../../Legacy%20Reports/MONOGRAPH-V4-V7-CUSTODY.md) retain existing source history rather than copying it into active retrieval.

## Historical raw-byte gaps

The following older Project attachments were listed but raw-byte retrieval was denied. Their exact wrapper identity and any unique contents cannot be certified in this pass: W14_Independent_Arithmetic_Replay.zip; FM06-W04-aggregate-48247492748.zip; FM06_Continuation_W04_W06_W07_W08_W09.zip and its (1) copy; FM06_W04_W06_Extension_Package.zip; FM06_W03_W05_Research_Package.zip; FM06_PaperI_Source_Verified.zip; FM06_Reviewer2_Revision_Package.zip; Nous_FM06_Specialist_Publication_Package.zip; FM06-Solo-Stock-Replay-Reproducibility.zip; FM06_Research_Manuscripts_v0.1.0.zip and v0.2.0.zip; FM06-Research-Handoff-2026-12-09.bundle; FM06_Batch1_Git_Import_Kit.zip. Corresponding technical and specialist directories already exist at the pinned research commit, but their presence is not proof of exact archive equivalence. No inaccessible attachment was deleted. Older rendered drafts and operational wrappers should not be imported by default; audit unique evidence if raw access becomes available. This is not a claim that every historical CI artifact or every Project file is now in Git.
