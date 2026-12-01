#!/bin/sh
# Replay from source using the pinned local toolchain and upstream working copy.
set -eu
cd "$(dirname "$0")"

python3 check.py replay-bounded 180 lean -o BoundedTable.olean BoundedTable.lean
for a in "$@"; do
    case "$a" in
        *[!0-9]*|'') exit 2 ;;
    esac
    ns="W03Analytic.Block${a}"
    python3 check.py "replay-block${a}" 600 lean -o "Block${a}.olean" "Block${a}.lean"
    python3 check.py "replay-interval${a}" 360 lean -o "Interval${a}.olean" "Interval${a}.lean"
    python3 check.py "replay-export${a}" 600 leanexport "Interval${a}" -- "${ns}.block_ok" "${ns}.factor_cost" "${ns}.interval_sound" "${ns}.budget_eq"
    python3 check.py "replay-independent${a}" 1800 con-ron --verified --jobs=1 "replay-export${a}.log"
    python3 check.py "replay-leanchecker${a}" 1200 leanchecker --from-export "replay-export${a}.log"
done
