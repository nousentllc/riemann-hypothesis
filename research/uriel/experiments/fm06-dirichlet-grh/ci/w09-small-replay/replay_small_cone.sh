#!/usr/bin/env bash
# Run inside the pinned, built Lean project. No OddScaleAll10M import is needed.
# Args: receipt/output directory, source-built checker executable, export inspector.
set -euo pipefail
out="$(realpath -m "$1")"
checker="$(realpath "$2")"
inspector="$(realpath "$3")"
test "$(git hash-object "$inspector")" = 659429a0509ed240bec427e4578f935d6c3d866d
control="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$out/bin"
cp "$control/small-cone-roots.txt" "$out/roots.txt"
cp "$inspector" "$out/inspect_export.py"
mapfile -t roots < "$out/roots.txt"
test "${#roots[@]}" = 2
lean --version > "$out/lean-version.txt"
grep -E 'version 4\.35\.0(,| |$)' "$out/lean-version.txt"
grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/lean-version.txt"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sysroot="$(lean --print-prefix)"
cp -L "$sysroot/bin/leanexport" "$sysroot/bin/leanchecker" "$out/bin/"
cp -L "$checker" "$out/bin/con-ron-source-built"
cp lake-manifest.json W09TailAdapter.lean W09SharpAssembly.lean "$out/"
(cd "$out" && sha256sum bin/* *.lean lake-manifest.json roots.txt inspect_export.py > input.sha256)
export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD:${LEAN_PATH:-}"
stream="$out/proof.ndjson"
# Partial export bytes and the GNU time receipt survive this bounded gate.
/usr/bin/time -v -o "$out/export.time" \
  timeout --signal=TERM --kill-after=15s 600s \
  lake env leanexport W09SharpAssembly -- "${roots[@]}" \
  > "$stream" 2> "$out/export.stderr"
(cd "$out" && sha256sum proof.ndjson > export.sha256)
python3 "$out/inspect_export.py" "$stream" "$out/roots.txt" "$out/export-inventory.json"
python3 - "$out/export-inventory.json" <<'PY'
import json, sys
data = json.load(open(sys.argv[1]))
if any(root['kind'] != 'thm' for root in data['roots'].values()):
    raise SystemExit('The selected roots must be theorem records with actual proof values')
PY
# The size threshold is an operational budget, not a predicted export size.
# A larger export is preserved for a separately measured resource decision.
size="$(stat -c %s "$stream")"
if (( size > 536870912 )); then
  printf '%s\n' "status=DEFERRED" "reason=export_exceeds_512_MiB_small_cone_budget" "bytes=$size" > "$out/REPLAY-VERDICT.txt"
  exit 2
fi
set +e
/usr/bin/time -v -o "$out/stock.time" \
  timeout --signal=TERM --kill-after=15s 900s \
  "$sysroot/bin/leanchecker" --from-export "$stream" 2>&1 | tee "$out/stock.log"
stock_codes=("${PIPESTATUS[@]}")
set -e
stock_rc="${stock_codes[0]}"
if (( stock_codes[1] != 0 )); then stock_rc="${stock_codes[1]}"; fi
if (( stock_rc == 0 )) && ! grep -Fq 'Lean default kernel accepts the solution' "$out/stock.log"; then stock_rc=65; fi
(cd "$out" && sha256sum -c export.sha256) > "$out/after-stock.log"
# Do not let a stock timeout prevent the independent implementation's own gate.
set +e
/usr/bin/time -v -o "$out/con-ron.time" \
  timeout --signal=TERM --kill-after=15s 900s \
  "$out/bin/con-ron-source-built" --verified --jobs=2 "$stream" 2>&1 | tee "$out/con-ron.log"
conron_codes=("${PIPESTATUS[@]}")
set -e
conron_rc="${conron_codes[0]}"
if (( conron_codes[1] != 0 )); then conron_rc="${conron_codes[1]}"; fi
if (( conron_rc == 0 )) && ! grep -Eq '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$' "$out/con-ron.log"; then conron_rc=65; fi
(cd "$out" && sha256sum -c export.sha256) > "$out/after-con-ron.log"
status=INCOMPLETE
if (( stock_rc == 0 && conron_rc == 0 )); then status=PASS; fi
printf '%s\n' "status=$status" "module=W09SharpAssembly" "roots=2" \
  "stock_exit=$stock_rc" "source_built_con_ron_exit=$conron_rc" \
  'scope=tail_arithmetic_and_no_strictness_at_three_only' \
  'finite_10M_replay=not_attempted' > "$out/REPLAY-VERDICT.txt"
cat "$out/REPLAY-VERDICT.txt"
(cd "$out" && sha256sum proof.ndjson *.txt *.json *.log *.time *.stderr > SHA256SUMS)
test "$status" = PASS
