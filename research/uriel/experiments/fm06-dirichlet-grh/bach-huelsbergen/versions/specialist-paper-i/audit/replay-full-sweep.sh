#!/usr/bin/env bash
# Usage: bash replay-full-sweep.sh EXTRACTED_PARENT NEW_OUTPUT_DIRECTORY [WORKERS]
# Regenerates every threshold using the original sweep (not a new full-range algorithm).
set -euo pipefail
source_root=$(realpath "$1")
workers=${3:-4}
mkdir "$2"
cd "$2"
compiler=${CXX:-c++}
"$compiler" --version > compiler.txt
"$compiler" -std=c++17 -O3 -pthread "$source_root/subgroup-record-sweep/sweep.cpp" -lz -o sweep
/usr/bin/time -v ./sweep 3 720000000 "$workers" prefix > prefix.log 2>prefix.time
/usr/bin/time -v ./sweep 720000001 999999999 "$workers" tail > tail.log 2>tail.time
mkdir full results
for x in prefix/*.u16le.gz tail/*.u16le.gz; do ln -s "../$x" "full/$(basename "$x")"; done
python "$source_root/subgroup-record-sweep/verify_sweep.py" full results --table "$source_root/subgroup-record-sweep/baseline/printed-table.csv" > results/summary.json
for file in summary.json records.csv high-tail.csv printed-status.csv; do cmp "results/$file" "$source_root/subgroup-record-sweep/results/$file"; done
python - "$source_root" <<'PY'
import csv,sys,pathlib
s=pathlib.Path(sys.argv[1])/'subgroup-record-sweep/results/blocks.csv';t=pathlib.Path('results/blocks.csv');a=list(csv.DictReader(s.open()));b=list(csv.DictReader(t.open()));assert len(a)==len(b)==1000
fields=['first','last','count','max_G','first_argmax','raw_sha256'];assert all(all(x[f]==y[f] for f in fields) for x,y in zip(a,b));print('all 1000 raw block digests match')
PY
