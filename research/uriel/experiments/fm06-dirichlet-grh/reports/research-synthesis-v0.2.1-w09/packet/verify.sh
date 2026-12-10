#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 checks/check_phase_domains.py > "$tmp/phase-check.log"
cmp "$tmp/phase-check.log" evidence/phase-check.log
echo "PASS  Phase domains at two precisions"
python3 checks/check_endpoints.py > "$tmp/endpoints.json"
cmp "$tmp/endpoints.json" evidence/endpoints.json
echo "PASS  Endpoint, finite-band and 336 elementary tail comparisons"
python3 checks/independent_middle.py > "$tmp/middle.log"
tail -n 1 "$tmp/middle.log"
g++ -O3 -std=c++17 checks/odd_rank_stress.cpp -o "$tmp/odd"
"$tmp/odd" > "$tmp/odd.json"
cmp "$tmp/odd.json" evidence/odd-rank-stress.json
echo "PASS  22,899 direct finite moduli and 82,020 rank comparisons"
