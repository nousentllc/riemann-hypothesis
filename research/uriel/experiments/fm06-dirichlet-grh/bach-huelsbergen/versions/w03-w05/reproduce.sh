#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
WORK=$(mktemp -d "${TMPDIR:-/tmp}/fm06-w03-w05.XXXXXXXX")
echo "Reproduction directory: $WORK"
(cd "$ROOT" && sha256sum -c SHA256SUMS)
cp -r "$ROOT/code" "$ROOT/inputs" "$WORK/"
mkdir -p "$WORK/receipts"
cp "$ROOT/"*.tex "$WORK/"
cd "$WORK"
for s in quadratic_conductor odd_obstruction odd_obstruction64 factorization_control; do
  g++ -O3 -std=c++17 -pthread "code/$s.cpp" -o "$s"
done
run(){ local name=$1; shift; "$@" > "receipts/$name.log" 2>&1; echo 0 > "receipts/$name.status"; }
run quadratic-pilot ./quadratic_conductor 20000 19 4 receipts/quadratic-pilot
run quadratic-original-tail ./quadratic_conductor 1000000000 97 4 receipts/quadratic-original-tail
run quadratic-1e10 ./quadratic_conductor 10000000000 127 4 receipts/quadratic-1e10
run quadratic-1e11 ./quadratic_conductor 100000000000 127 4 receipts/quadratic-1e11
run odd-pilot ./odd_obstruction 3 10000000 4 receipts/odd-pilot.csv
run odd64-pilot ./odd_obstruction64 3 10000000 4 receipts/odd64-pilot.csv
run endpoint-controls python code/endpoint_and_wheel_controls.py receipts
run statistical python code/statistical_audit.py inputs/parent inputs/source inputs/prior/point-recheck.json receipts
run campaign-controls python code/validate_campaign.py
./factorization_control > receipts/factorization-control.csv
echo 0 > receipts/factorization-control.status
python - <<'PY'
from sympy import factorint
from pathlib import Path
import csv
p=Path('receipts')
a,b=[sorted(list(csv.DictReader((p/x).open())),key=lambda r:int(r['first'])) for x in ('odd-pilot.csv','odd64-pilot.csv')];assert a==b
for line in (p/'factorization-control.csv').read_text().splitlines():
    n,*items=line.split(','); got={int(k):int(v) for k,v in (x.split(':') for x in items)};assert got==factorint(int(n))
print('Pilot coverage and factorization controls PASS')
PY
if [[ ${1:-quick} == full ]]; then
  run odd-extension ./odd_obstruction 1000000001 3356929784 4 receipts/odd-extension.csv
  run odd64-extension ./odd_obstruction64 3356929785 10000000000 4 receipts/odd64-extension.csv
  python code/finalize_coverage.py
else
  echo 'Quick mode: full odd-order coverage not freshly rerun. Use full to reproduce the 10^10 result.'
fi
printf 'Reproduction outputs retained at %s\n' "$WORK"
