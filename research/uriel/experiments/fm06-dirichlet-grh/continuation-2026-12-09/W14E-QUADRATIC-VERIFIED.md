# W14E quadratic conductor and all-order reference acceptance

Source commit 04e67c653c83d59a78dbc09b42099e1905f9da66. Workflow 48363553222, job 148516313619, conclusion success. Artifact 16315220375, workflow-reported ZIP SHA-256 74f163f8a9d78cb42f0003c2e160864875c152bba95c3b62c88b3a369da5c1e2. All 28 named roots accepted. Original W14D.2 exact odd pilot was regenerated and passed. All arithmetic and concrete square controls are no-choice; mathematical roots use only standard axioms. 1226 unit witnesses, 61 moduli 3..63, 3 positive controls, 5 negative controls, interval and fullGeneration accepted. For every positive n<=63, ¬ generationFails n 13, with no quadratic hypothesis. Necessary primitive quadratic conductor shape: n>=3, even conductor divisible by four, no 16 divisor, no odd prime square. Necessary minimal quadratic cost shape: >=3, no odd square or 16 divisor. The initial run failed on cast transport and the Boolean conjunction lemma; repaired without changing conclusions.

Source digests:
"QuadraticArithmetic.lean": "da2399f91bbb7e546bc35893015c4e0c99630cf7155ed3b9555659fc198402d8",
"QuadraticBridge.lean": "afd7ca42ccee73578f25c4356c29f961c2b2d23ed302103cc18118cb7d09c7bb",
"QuadraticPilot.lean": "0e7ee4b0e15ff6c8029d5b794773f40498bb59e4a752d88943af457510bae98d"

The exhaustive square-times-word checker is a reference for small domains, not scalable large-domain quadratic certification. The 100B discriminant/wheel correspondence, coverage and envelope remain open. No independent replay of this new layer yet.