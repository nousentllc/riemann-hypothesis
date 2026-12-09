# W14F — exact small reference envelope accepted

Proof source b0f793ba62944ac85f6d68c7abe8b438a6c0ff1d. Workflow 48364532434, job 148519805170, conclusion success. 32 new audited roots. Artifact 16314172890; workflow-reported ZIP SHA-256 56fb8272f8458f212d1c1398539190cfddb912903b5af2034f69a4659e80cf1d.

The kernel accepted exactRecords and exactEndpoints: for all n<=63, strictRecord n iff n is a listed record modulus, and each listed row gives its least integer generation cutoff. Exact six rows (3,2),(4,3),(6,5),(12,7),(20,11),(24,13). 1226 upper unit-word witnesses, six proper-subgroup lower witnesses, 2 explicit positive and 6 negative controls, all accepted or rejected as specified. Concrete checks use kernel decide with no Classical.choice; theorem conclusions only standard axioms. The monotonicity and recordEnvelopeCorrect theorem make the coverage and strict endpoint hypotheses explicit. No claim of an exact least cutoff for every non-record modulus beyond its checked upper bound.

Source hashes:
"RecordArithmetic.lean": "b342e9cdce7e59f470791a8a0cfdcf032613fd1acba6f95bf4bb77dc1fd4a58f",
"RecordBridge.lean": "7844c337eaa257d8fbed7b642912fdbd8007dc5c577790f30ba3af60116863af",
"RecordPilot.lean": "19d2e8d84059c6cad931614c34804a476880e638a846de746c654ffc7e0d1ba2"

This closes the full reference pipeline (including both character-order branches and exact record envelope) at the fixed pilot scale, not the historical 100B formal proof. The current benchmark measures actual kernel resource growth; scalable quadratic correspondence/wheel completeness, large-domain coverage, independent replay of the newer layers and technical report remain open.