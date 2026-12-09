# FM-06 continuation CI (W04 and W06)

Scientific input: immutable checkpoint `107a1194d4f48458a66340935fb889d03b13ab09`. The archived campaign is not rewritten. W04 tests a fresh common executable from the exact cutoff-139 source and uses the archived controls, with stronger receipt, plan and digest checks. The 88 remaining minimal-cost intervals are generated from the pinned CSV. Eight matrix jobs may run concurrently. A full PASS requires the preflight, all 88 jobs of the same run/attempt, the complete receipt sets, zero odd-order obstructions, both exact endpoint methods, and the archived validator with `--require-full`. Missing jobs or an obstruction fail the gate. The binary digest identifies the actual shared verifier. The earlier baseline is inherited, not independently rerun. A successful gate is computational evidence under the stated reductions, not a Lean proof.

W06 checks only the five exact candidate declarations on the pinned Lean 4.35.0 / Mathlib commit. It records dependency revisions, source hashes, compiler log and the exact transitive axiom set from a fresh importing audit module. The only permitted axioms are `propext`, `Classical.choice`, `Quot.sound`. Any other axiom, absent report, build failure or pin mismatch fails. A successful build is not an independent export replay; conductor shape, certified endpoints and the numerical-to-formal coverage bridge remain separate tasks.

Workflows are push-triggered only for their own workflow path on the designated public FM-06 branch, and support manual dispatch when present on the default branch. Artifact names include run ID and attempt; artifacts are retained for 90 days. Retry a whole run rather than only failed jobs: different attempts intentionally cannot be mixed. Download and preserve accepted artifacts before expiry. The workflows do not automatically publish results, commit verdicts, or change the monograph. On failure inspect logs and do not upgrade any record or proof claim.

## Local replay

From an exact materialized W04/W06 checkpoint on GNU/Linux, with Python/SymPy and C++17:
```sh
python3 w04_gate.py selftest --root /path/to/w04
python3 w04_gate.py prepare --root /path/to/w04 --out /path/to/new-build
python3 w04_gate.py shard --root /path/to/w04 --build /path/to/new-build --name missing-001 --out /path/to/new-receipt
python3 lean_gate.py --selftest
python3 lean_gate.py --root /path/to/w04 --out /path/to/new-lean-audit
```

Do not confuse local mutation controls or pilot results with completion of the 87.78-billion-candidate gap. Current scientific status remains the 12.2-billion certified prefix / 21 strict records, and W06 has no accepted new declarations until a real kernel run and axiom audit succeed.
