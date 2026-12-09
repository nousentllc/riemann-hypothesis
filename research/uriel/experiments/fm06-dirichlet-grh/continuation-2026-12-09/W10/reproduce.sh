#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 w08.cpp -o "$tmp/w08"
g++ -O3 -std=c++17 w08-alt.cpp -o "$tmp/w08-alt"
"$tmp/w08" 3 100000000 > "$tmp/train.txt"
awk '$1 ~ /^[0-9]+$/ {print $1,$2,$3}' "$tmp/train.txt" > "$tmp/rates.txt"
diff -u frozen-rates.txt "$tmp/rates.txt"
"$tmp/w08" 100000001 1000000000 frozen-rates.txt > "$tmp/retrospective.txt"
"$tmp/w08" 1000000001 2000000000 frozen-rates.txt > "$tmp/holdout.txt"
"$tmp/w08-alt" 1000000001 2000000000 frozen-rates.txt > "$tmp/holdout-alt.txt"
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys,math
tmp=Path(sys.argv[1])
for name in ("train.txt","retrospective.txt","holdout.txt","holdout-alt.txt"):
    expected=Path("holdout.txt" if name=="holdout-alt.txt" else name).read_text().splitlines()
    actual=(tmp/name).read_text().splitlines()
    assert expected[:2]==actual[:2] and len(expected)==len(actual), name
    for e,a in zip(expected[2:],actual[2:]):
        e,a=e.split(),a.split()
        assert e[:4]==a[:4] and all(math.isclose(float(x),float(y),rel_tol=1e-11,abs_tol=1e-10) for x,y in zip(e[4:],a[4:])), name
print("W08 integer counts and model predictions match")
PY
python3 w07-root-controls.py > "$tmp/root.json"
diff -u w07-root-controls.json "$tmp/root.json"
