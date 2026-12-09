#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null || { echo 'No lake toolchain found; no formal verdict.' >&2; exit 127; }
lake update
lake exe cache get
lake build FM06 2>&1 | tee build.log
lake env lean FM06/PrimeOrder.lean 2>&1 | tee prime-order.log
lake env lean FM06/InverseObstruction.lean 2>&1 | tee inverse-obstruction.log
# Do not treat exit 0 alone as an axiom/target audit. Inspect every #print axioms
# result and check that no sorryAx or native-computation dependencies occur.
