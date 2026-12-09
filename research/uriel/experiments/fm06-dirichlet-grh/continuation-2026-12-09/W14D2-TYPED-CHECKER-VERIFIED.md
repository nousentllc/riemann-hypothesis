# W14D.2 — accepted typed checker soundness, pilot generator pending

Proof commit a92ca1f8abb4f3fdda3f309ebd58c96c228e2e3e. Run 48349959050, job 148467433473. The source build and 41-target axiom audit both succeeded, then the generated TypedPilot.lean failed syntax elaboration (missing structure-field separators). Overall run failure must be retained, not represented as a green full workflow.

- Source Git blob 24a68421177212299c75d59ddb5e3d2976a59a25; SHA-256 b2ce61831b79c50c8aa319c375dc5eca0af0b329c23897fd4d90a9af8d48d5b2.
- Audit Git blob 8c11a744879452a23d6e4bb661e1e54e9945ce33; SHA-256 76b804b4eccbc432063949af0e3093132fabecd3ca14d56378167aece65ab707.
- Artifact 16308682008, ZIP SHA-256 f7e2d8dee0221ff0a4d2c9d3742d27d1e2155e5169a8bc8b344b55dc779a9e27. Contains successful source verdict as well as failed pilot log; not yet a completed interval certificate.
- All 41 named roots within the standard axiom whitelist. In particular fullCertificateCheckSound and boundedGenerationFromExecutableCertificates accepted. No assumed checker-soundness premise remains in the latter. Exact finite interval acceptance and order-two exclusion remain explicit.
- Generator emitted 47 relevant tuples / 48 unique supplied pairs including the inactive case, six positive and ten negative controls. Generated source SHA-256 d282b9440e28e83703520171fcd7effc3282b7eacb95d65ca439646ce37b5a5d (failed serialization). Generator-only repair 0733c2b21e61781cec5bed737eed0df986fa60df. No cap, cutoff, controls or theorem changed.

The D.3 source is independently isolated under ci/w14-scaling. The new workflow pins this accepted 41-root source and rebuilds it before checking its new roots, without treating the failed pilot as acceptance. Benchmarks remain pending. This checkpoint belongs in the combined W14 report, not a new standalone publication.