# Smaller Moduli, Larger Witness Sets

FM-06 W03 · Chunk 4 technical addendum · 1 December 2026

Lean proved the original `LLS.Check.checkChunk 1024 10 1048576 2097152 = true` and its soundness theorem under exactly `propext`, `Classical.choice`, and `Quot.sound`. The schedule contains **711 original blocks** across **1,048,576 moduli**. Lean separately proved the joined theorem for `LLS.Good2 q` on `[2^20, 2^2500)` under the same axioms. The export selected the exact original field, its soundness theorem, the schedule acceptance proof, and the axiom-free row count. [Lean readback](LowerGrouped4.log)

Both checkers accepted the same 286,072,271-byte export. Verified con-ron accepted 56,962 declarations in 1657.21 seconds. Lean's replay took 2472.23 seconds. [Exact roots, checker commands and output hashes](chunk4-result.json)

The initial two-worker con-ron run was paused for 300 seconds, then stopped when both processes continued to spend much of their time waiting on memory. The replay above used one worker after Lean exited. [Initial checker log](chunk4-conron-two-workers.log) · [Initial receipt](chunk4-conron-two-workers.json) · [Run adjustment](checker-sequencing.json)

The divisor sieve left 291 pooled exceptions. Eleven sequential generation batches checked 1,801 local prime-power stages. The largest numerical batch used 9,716,514,816 bytes peak RSS. Forty cutoff families were checked in 20 numerical pairs. After 6 individually linked batches, the remaining pairs were grouped to reduce repeat loading of the same Lean environment. [Prior numeric survey and seed controls](../lower/REPORT.md) · [Module time, peak memory and proof hashes](module-timings.csv)

A numerical follow-up found modular-order witnesses for all 1,801 chunk-4 prime-power stages and all 11,265 stages in chunks 1–3. For odd prime powers and the small even cases, a witness for each prime dividing the size of the unit group forces the generated subgroup to have the full size. For larger powers of two, a word of half the group order and a second word outside its cyclic subgroup suffice. The scout checked the latter distinction modulo eight. Lean checked both group-order lemmas and used one to prove the exact local test `reachesAll 529 [171] = true` under the three standard axioms. It shifts the certificate to three modular powers and uses the existing reachability characterization to obtain the original Boolean statement. The reusable primitive-residue lemma then proved all 13 exact local tests from the chunk-4 data with prime-power modulus at least 289. The compiled original schedule uses the earlier search certificates. Schedule integration and matched timing remain open. [Order-witness scout](order-scout.json) · [Group lemmas and axioms](OrderWitness.log) · [Exact local test](OrderReach529.lean) · [Thirteen proof results](order-large-stages-result.json)

Bach and Miller each now depend on four native axioms for chunks 0–3. The exact types retain the original Dirichlet nonvanishing premise. The consumer build checked the removal of the chunk-4 axiom relative to the verified five-axiom checkpoint. [Types and axiom sets](LowerConsumers4.log) · [Exact difference](axiom-delta4.json)

A second generation in a fresh working directory reproduced all 92 generated input files byte for byte. [Regeneration hashes](regenerated4.json)

From the experiment directory, set the absolute-path variables used in the earlier named report, with `FM06_LOWER_BUILD` set to the completed output of its source replay. Use the same replay command with a fresh work directory and `--order-only` to build the modular-order pilot modules.

```sh
python3 records/chunk4/replay_chunk4.py --bin "$FM06_BIN" --lls "$FM06_LLS_CHECKOUT" \
  --lower "$FM06_LOWER_BUILD" --prior11 "$FM06_CHUNK11_BUILD" --prior12 "$FM06_CHUNK12_BUILD" \
  --prior13 "$FM06_CHUNK13_BUILD" --prior14 "$FM06_CHUNK14_BUILD" --work /tmp/fm06-replay-chunk4
python3 records/chunk4/regenerate_chunk4.py --generator records/lower/generate.py --uniform "$FM06_CHUNK12_BUILD" --pilot "$FM06_CHUNK11_BUILD/chunk10-frontier.json" --work /tmp/fm06-chunk4-regenerated
python3 records/chunk4/probe_order_certificates.py records/lower /tmp/fm06-order-scout.json
python3 records/chunk4/render_order_stages.py records/chunk4/seeds4.json /tmp/OrderLargeStages4.lean
```
