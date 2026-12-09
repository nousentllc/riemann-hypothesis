#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
if [[ $# -lt 2 || $# -gt 3 ]]; then echo "Usage: $0 missing-NNN OUTPUT_DIRECTORY [threads=4]" >&2; exit 2; fi
name=$1; mkdir -p "$2"; OUT=$(cd "$2" && pwd); threads=${3:-4}
[[ $name =~ ^missing-[0-9]{3}$ ]] || exit 2
read -r lo hi total < <(awk -F, -v n="$name" '$1==n{print $2,$3,$4}' "$ROOT/shard-plan.csv" | tr -d '\r')
[[ -n $lo && -n $hi && -n $total ]] || exit 2
for f in "$OUT/$name.csv" "$OUT/$name.log" "$OUT/$name.status"; do [[ ! -e $f ]] || { echo "Refusing to overwrite $f" >&2; exit 2; }; done
# Fresh executable in a disposable per-shard directory; source identity retained.
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++17 -pthread -DCUTOFF=139 "$ROOT/code/odd_harmonic.cpp" -o "$work/odd139"
sha256sum "$ROOT/code/odd_harmonic.cpp" > "$OUT/$name.source.sha256"
sha256sum "$work/odd139" > "$OUT/$name.binary.sha256"
set +e
/usr/bin/time -f 'peak_rss_kib=%M elapsed_s=%e' "$work/odd139" "$lo" "$hi" "$threads" "$OUT/$name.csv" 500000000 > "$OUT/$name.log" 2>&1
status=$?
set -e
printf '%s\n' "$status" > "$OUT/$name.status"
sha256sum "$OUT/$name.csv" "$OUT/$name.log" "$OUT/$name.status" > "$OUT/$name.receipts.sha256"
exit "$status"
