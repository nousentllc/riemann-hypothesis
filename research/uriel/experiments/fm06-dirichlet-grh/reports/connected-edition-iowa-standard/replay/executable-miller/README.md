# From a witness bound to an executable Miller test

This investigation concerns the arithmetic performed by the existing FM-06 Python adapter. The companion chapter explains the mathematical correspondence, the distinction between model equivalence and execution of the Python runtime, and the handling of inconclusive finite precision.

## Reproduction

Use Python 3.11 or later and the pinned Lean 4.36.0 toolchain. Set `FM06_LEAN_BIN` to its executable directory and `FM06_LLS` to a built checkout of LLS revision `649ccd812871bba1c41e7a9783ac267d4bdce574` with its exact package graph. The Miller source resolves to `b484d444b20cd5693d6a7117389eb6adc6ccfec4` and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project dependency recovery record supplies acquisition paths and license observations. Set `FM06_ADAPTER` to the experiment's `records/baseline/scripts/miller_adapter.py`. Its SHA-256 is `cad4aee8247ec51877e4179a4fac95efb22c72f2d854bd36f17168e7bfd7f09f`. Work in a disposable copy of this directory. The scripts write local build products and overwrite their own measured outputs.

```sh
FM06_MODULE=PythonBase python3 -B check_export.py
FM06_MODULE=PythonBase python3 -B compare.py
FM06_MODULE=AdapterClosure python3 -B check_export.py
FM06_MODULE=AdapterClosure python3 -B compare_cutoff.py
```

The checker driver records the exact binary identities, wall time, user and system CPU time, and peak resident memory. Each separate proof stream has a byte length, SHA-256, proof-bearing theorem records, and axiom inventory. A verdict requires a successful exit, the checker's affirmative output, and the original digest after replay. Different toolchain builds on another platform can have different binary identities. The private NDJSON exports are regenerable from the distributed sources.

The first export attempt used the pinned exporter with another Lean installation still visible on its executable search path. The exporter refused the incompatible Init object before producing a proof stream. The replay driver selects the pinned executable directory and system root before it invokes the exporter. The preserved first-attempt receipt identifies its exit and empty output. Later proof streams have separate identities.

The admitted base corpus includes all base–modulus pairs with odd modulus from 3 through 255 and 63 additional pairs at nine larger moduli. The cutoff corpus records exact rational numerators and denominators. Four cases were selected near an integer using floating point as a discovery aid. The measured results use rational arithmetic throughout. Inputs that exhaust the precision schedule return an explicit unresolved result. This experiment supplies no uniform complexity bound on the number of terms needed to decide a floor.
