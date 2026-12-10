# W09 27-cell retrospective replication

10 December 2026. Wave C preparatory study v0.1.0.

This study freezes and reproduces the 27-cell alternative discovered during the 10 December formal review. The fifteen additional cells were selected after exploratory calculation. The expected margins were already visible when this protocol was written. This is a retrospective replication with frozen inputs, with no claim of prospective preregistration or external replication.

## Questions and fixed decisions

H1 is that the same 27 cells reproduce positive paired margins for both parities under directed integers and Arb. H2 is that the simpler parity-dependent costs also suffice, using 2F for even characters and Q2 for odd characters of prime order. H3 is that a floor, coverage, cardinality, or precision problem invalidates the proposed extension. These are overlapping mathematical tests. No posterior probability is estimated from deterministic reruns.

The input table begins at 10.03897 and reaches 58.04575811833818. Its first fifteen rows use a = 0.46. Its final twelve rows exactly reproduce the original input objects and all accepted numerical outputs. The interval ending 16.11809565095832 joins the original first interval. The finite frontier for this candidate is 22,901, with the first analytic modulus 22,902. All cutoffs, smoothing values, primorial counts, series depths, precision levels, and acceptance conditions are fixed in the source and PROTOCOL.json.

The original route through ten million and its twelve-cell certificate remain the Wave B control. The new study is stored separately for later Wave C consideration.

## Reproduction

Run these commands from this directory with Node and Python 3.12 available.

```sh
python3 -m pip install -r requirements.txt
python3 verify.py --out /tmp/fm06-27-cell-reproduction
python3 -m unittest test_audit_endpoints.py
python3 -O -m unittest test_audit_endpoints.py
```

Use an empty output directory. The verifier checks its exact input and code hashes before calculation. It runs the unchanged twelve-cell control, reruns every exploratory 27-cell numerator, then evaluates the direct Arb formulation at 256 and 384 bits. Exact rational logarithm enclosures independently check all 27 integer cutoffs, every primorial cardinality, the overlap at 22,902, and the upper overlap at 58. The degree-2 phase counterexamples and the exact subgroup computation G(30,030) = 31 serve as controls. Twenty-five malformed or altered inputs must fail for their expected reason.

The primary test requires positive paired lower bounds for both parities. The odd prime-order refinement is also recorded and required positive. The sensitivity test requires positive bounds using 2F for even characters and Q2 for odd prime-order characters. The coarse odd 2F comparator is reported on every cell, including its negative values. It is outside the primary acceptance rule because the protocol explicitly tests the stronger paired cost. No numerical settings are selected during verification.

## Formula and character restrictions

The directed implementation sums elementary series with explicit remainders and uses reflection to evaluate the logarithmic derivatives at positive arguments. The Arb implementation evaluates the zeta derivatives at the negative argument directly. The two implementations share the underlying analytic derivation. Their numerical agreement does not establish that derivation's hypotheses or its application to all admissible characters.

The unrestricted paired estimate bounds the entire phase domain for each exceptional prime. Q2 = 2 times the odd-index coefficient sum bounds the actual cost only after an odd character has been shown to have prime order and hence order two. Primitive descent must preserve that order through the surjective map on unit groups. The conductor saving, sorting of upper enclosures and primorial cardinality bound must be justified before applying the top-k inequality to the mathematical character.

## Elementary Lean gate

W09TwentySevenEndpoints.lean imports the pinned W09Elementary module and contains 30 audited declarations. They comprise a general strict-floor transfer lemma, overlap at 22,902, 27 strict floor identities and the complete interval cover. These declarations address elementary real arithmetic only. The hosted workflow records the theorem output, standard-axiom audit, toolchain and resource use.

The 27 analytic exclusion implications, a seven-band finite wrapper, the final global interface, exact analytic assumptions, and specialist review remain open. An accepted endpoint gate alone cannot promote the global bound or the manuscript.

## Source identities

The original twelve-cell input SHA-256 is cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927. The original directed verdict SHA-256 is e486f15775de5f55a2f342b73c2092206ba1bf6523020a162d41d66d3f384cf7. The accepted Wave A checkpoint is 46b470bc0b442fb0f61c3e183140edfda403deb1. The exploratory calculation used candidate a96e7937bb8ec22c4e63a8d7f2824393c7b9436b and the exact additional table delivered with the formal review. The preserved baseline directory records those historical values. GIT-PAPER-VERIFICATION.json separately verifies the existing corrected W09 paper against all 29 committed packet files.
