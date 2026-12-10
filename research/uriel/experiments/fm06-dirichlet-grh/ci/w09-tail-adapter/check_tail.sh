#!/usr/bin/env bash
# Run in a prepared, pinned Lean project with both accepted prerequisite oleans.
set -euo pipefail
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
  echo 'Usage: bash check_tail.sh LEAN_PROJECT RECEIPT_DIRECTORY [full|tail-only]' >&2
  exit 64
fi
source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
project_dir="$(cd -- "$1" && pwd)"
mkdir -p -- "$2"
receipt_dir="$(cd -- "$2" && pwd)"
mode="${3:-full}"
case "$mode" in
  full) modules=(W09TailAdapter W09SharpAssembly); audit_args=() ;;
  tail-only) modules=(W09TailAdapter); audit_args=(--tail-only) ;;
  *) echo 'Mode must be full or tail-only' >&2; exit 64 ;;
esac

cp -- "$source_dir/targets.txt" "$source_dir/audit_tail.py" "$source_dir/test_audit_tail.py" "$source_dir/check_tail.sh" "$receipt_dir/"
cp -- "$source_dir/W09TailAdapter.lean" "$source_dir/W09SharpAssembly.lean" "$receipt_dir/"
cd -- "$project_dir"
test -s W09GlobalEnvelope.olean
test -s W09UniformTail.olean
lake env lean --version | tee "$receipt_dir/lean-version.log"
grep -Eq 'version 4\.35\.0(,| |$)' "$receipt_dir/lean-version.log"
export LEAN_PATH="$project_dir/.lake/build/lib/lean:$project_dir:${LEAN_PATH:-}"
: > "$receipt_dir/kernel.log"
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" .
  /usr/bin/time -v -o "$receipt_dir/$module-resource.log" timeout 1800 lake env lean -o "$module.olean" "$module.lean" 2>&1 | tee "$receipt_dir/$module.log"
  cat "$receipt_dir/$module.log" >> "$receipt_dir/kernel.log"
  cp -- "$module.olean" "$receipt_dir/"
done
python3 "$receipt_dir/test_audit_tail.py" 2>&1 | tee "$receipt_dir/auditor-tests.log"
python3 -O "$receipt_dir/test_audit_tail.py" 2>&1 | tee "$receipt_dir/auditor-tests-optimized.log"
python3 "$receipt_dir/audit_tail.py" "$receipt_dir" "${audit_args[@]}" | tee "$receipt_dir/verdict.json"
(cd -- "$receipt_dir" && sha256sum -- *.lean *.olean *.json *.py *.sh *.log targets.txt > SHA256SUMS)
