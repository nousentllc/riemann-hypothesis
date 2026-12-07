#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 ]]; then
    printf '%s\n' 'Usage: bash reproduce.sh NEW_OUTPUT_DIRECTORY [WORKERS]' >&2
    exit 2
fi
source_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
workers=${2:-6}
mkdir -- "$1"
cd -- "$1"
mkdir reference results

compiler=${CXX:-c++}
"$compiler" --version > compiler.txt
"$compiler" -std=c++17 -O3 "$source_root/baseline/bh_sweep.cpp" -o original
"$compiler" -std=c++17 -O3 -Wall -Wextra -Wconversion -pthread "$source_root/sweep.cpp" -lz -o sweep

(
    cd reference
    ../original 10000000 > records.txt
)
cmp "$source_root/baseline/published-records-1e7.txt" reference/records.txt
./sweep 3 720000000 "$workers" prefix > prefix.log
./sweep 720000001 999999999 "$workers" tail > tail.log
mkdir full
for shard in prefix/*.u16le.gz tail/*.u16le.gz; do
    ln -s "../$shard" "full/$(basename "$shard")"
done
python3 "$source_root/verify_reference.py" full reference/g_values.bin > results/prefix-replay.txt
python3 "$source_root/verify_sweep.py" full results --table "$source_root/baseline/printed-table.csv" > results/summary.json
PYTHONDONTWRITEBYTECODE=1 python3 "$source_root/verify_points.py" full results --printed "$source_root/baseline/printed-table.csv" > results/point-checks.json
(cd results && python3 "$source_root/verify_tables.py" > table-comparison.json)
cmp "$source_root/results/table-comparison.json" results/table-comparison.json
cmp "$source_root/results/summary.json" results/summary.json
cmp "$source_root/results/records.csv" results/records.csv
cmp "$source_root/results/high-tail.csv" results/high-tail.csv
cmp "$source_root/results/printed-status.csv" results/printed-status.csv
