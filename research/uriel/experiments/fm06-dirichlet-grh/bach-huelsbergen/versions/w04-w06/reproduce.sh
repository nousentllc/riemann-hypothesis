#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
WORK=$(mktemp -d "${TMPDIR:-/tmp}/fm06-w04w06.XXXXXXXX")
(cd "$ROOT" && sha256sum -c SHA256SUMS)
cp -r "$ROOT/code" "$ROOT/inputs" "$WORK/"; mkdir -p "$WORK/receipts"
cp "$ROOT/receipts/quadratic-1e11-candidates.csv" "$WORK/receipts/"
cd "$WORK"
for name in odd_harmonic harmonic_factorization_controls quadratic_conductor; do
 g++ -O3 -std=c++17 -pthread "code/$name.cpp" -o "$name"
done
g++ -O3 -std=c++17 -pthread -DCUTOFF=7 code/odd_harmonic.cpp -o odd7
run(){ local name=$1; shift; "$@" > "receipts/$name.log" 2>&1; echo 0 > "receipts/$name.status"; }
run quadratic-1e11-y139 ./quadratic_conductor 100000000000 139 4 receipts/quadratic-1e11-y139
./harmonic_factorization_controls > receipts/harmonic-factorization.csv 2> receipts/harmonic-factorization.log; echo 0 > receipts/harmonic-factorization.status
set +e
./odd7 3 20000 4 receipts/harmonic-positive.csv 5000 > receipts/harmonic-positive.log 2>&1
st=$?; set -e; [[ $st == 1 ]]; echo "$st" > receipts/harmonic-positive.status
python code/recheck_controls.py receipts inputs/parent-positive-control.log
python code/recheck_quadratic139.py receipts
run harmonic-pilot ./odd_harmonic 10000000001 10020000000 4 receipts/harmonic-pilot.csv 500000000
run odd139-high-end ./odd_harmonic 99980000001 100000000000 4 receipts/odd139-high-end.csv 500000000
if [[ ${1:-quick} == recorded-extension ]]; then
 run odd139-block02 ./odd_harmonic 10020000001 10200000000 4 receipts/odd139-block02.csv 500000000
 run odd139-block03 ./odd_harmonic 10200000001 11200000000 4 receipts/odd139-block03.csv 500000000
 run odd139-block04 ./odd_harmonic 11200000001 12200000000 4 receipts/odd139-block04.csv 500000000
fi
printf 'Fresh replay outputs: %s\n' "$WORK"
