# Proof-byte replay record

The two new small exports have terminal acceptance by stock Lean and verified con-ron. The core integer proof has an empty axiom list; the five generic real aggregation proofs use the standard three axioms. Their inventories state the exact theorem scopes. `COMPRESSED-CUSTODY.json` verifies that the supplied Zstandard streams restore the exact checked bytes.

## Separate million-domain aggregate

The original 1,332,467,933-byte export was recovered from its four pinned archive parts and checked against the preserved whole-archive and stream hashes. A fresh inventory confirms the intended theorem `FM06.OddScale.B1000000Y167.completeOdd`, with an actual type and proof value, 24,619,215 records and only the standard three axiom declarations. Its SHA-256 is `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d`.

| Fresh attempt | Time limit | Terminal outcome |
|---|---:|---|
| Bundled verified con-ron, two workers | 1,200 seconds | Timed out; no acceptance verdict |
| Stock Lean `--from-export` | 1,200 seconds | Timed out; no acceptance verdict |
| Pinned source-built verified con-ron, six workers | 1,800 seconds | Timed out; last printed counter was 93,000 of 136,041 declarations |

All three checker processes were reaped after the controlled time limit, and all three after-checks confirmed unchanged proof bytes. The memory guard was not the terminating condition. These are incomplete attempts, not mathematical rejections. Their different counters, implementations and worker settings do not support a controlled speed comparison or a completion-time estimate. The actual receipts and progress logs are preserved, together with the terminal aggregate `replay/million/ATTEMPT-SUMMARY.json`. No checker is left running for a later response.

The recovery record for the source-built checker describes its identity before execution. Later execution is recorded separately in `million/source-built-six/`; its earlier `NOT_EXECUTED` custody status is historical, not the current attempt status.

## Reproduction

Use the complete package README for exact toolchain pins, stream hashes and commands. `run_bounded_checker.py` requires Linux/POSIX process controls. `recover_million.py` downloads pinned archive parts only when the exact stream is absent. `inventory_selected_root.py` checks custody and declarations, and is not a proof checker. `summarize_million.py` reads only completed attempts and does not rerun them. No acceptance of a smaller proof or a source/hash check is promoted to acceptance of a larger theorem.
