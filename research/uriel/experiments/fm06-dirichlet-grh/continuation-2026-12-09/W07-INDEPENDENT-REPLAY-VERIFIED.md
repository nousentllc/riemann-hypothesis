# W07 independent proof-export replay: accepted

Proof source commit 448121ad0e29a5a77983471d1b3dc7456d7f6ae0; workflow commit 201259e68b9c217153281c4f0af31bf4bcd75f3e. Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

- Run: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48275510565
- Artifact: https://github.com/nousentllc/riemann-hypothesis/actions/runs/48275510565/artifacts/16268497848
- Artifact ZIP SHA-256 (workflow reported): d5309874170ae1f0c07fb38381e354fd290a982e4efb6d8d922dd87498a8c212
- Export SHA-256: efa92cc6d7b817665c562f50142a17e4decafe3a287023655146f02f6fb65570
- Bytes 384950902; NDJSON records 7119224; 34 proof-bearing named roots, all audited.
- Axioms: Classical.choice, Quot.sound, propext.
- Stock leanchecker --from-export: accepted. con-ron --verified --jobs=2: accepted 56550 declarations. Export hash matched after each run.
- Binary SHA-256: lean bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38; leanexport f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074; leanchecker 12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6; con-ron 60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec.

The receipt is transcribed from successful workflow logs; the archive itself contains receipts, not the large export. The checker is the release-bundled independent implementation, not independent external replication by a third party. The accepted source covers the exact global primitive odd-prime-order character product, not the later 43-root character-line extension. The line extension's last failed run 48275588291 had one reflexive inequality error; repair a6bba169f68508ab6d7865182f8c8a4a43907fb2 submitted separately. No GRH premise is used by the counting result.
