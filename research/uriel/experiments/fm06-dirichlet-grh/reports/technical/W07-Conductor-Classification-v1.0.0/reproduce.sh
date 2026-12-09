#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
sha256sum -c SHA256SUMS
dest="$1"
mkdir "$dest"
dest="$(cd "$dest" && pwd)"
cp proof/* "$dest/"
cd "$dest"
mv lake-manifest.json expected-lake-manifest.json
lean --version | tee lean-version.log
grep -E 'version 4\.35\.0(,| |$)' lean-version.log
python3 test_audit.py
lake update 2>&1 | tee lake-update.log
python3 - <<'PY'
import json, subprocess
def pins(path):
    return {p["name"]:(p.get("url"),p["rev"]) for p in json.load(open(path))["packages"] if p.get("type")=="git"}
expected=pins("expected-lake-manifest.json")
if expected != pins("lake-manifest.json"):
    raise SystemExit("dependency manifest mismatch")
for name,(_,rev) in expected.items():
    if subprocess.check_output(["git","-C",".lake/packages/"+name,"rev-parse","HEAD"],text=True).strip()!=rev:
        raise SystemExit("dependency revision mismatch: "+name)
if expected["mathlib"][1]!="56a005855ea17e0b0958f73ec801ae140b0a1679":
    raise SystemExit("mathlib pin")
PY
lake exe cache get 2>&1 | tee cache.log
lake env lean -o ConductorReduction.olean ConductorReduction.lean 2>&1 | tee kernel.log
python3 audit.py . a6bba169f68508ab6d7865182f8c8a4a43907fb2 b29456b7fbf129149a7890a1bd85755ed50bb678 a77cbb81ada1ffb0344718e34d3004af19bb69e7
mapfile -t roots < roots.txt
test "${#roots[@]}" = 43
sysroot="$(lean --print-prefix)"
sha256sum "$sysroot/bin/lean" "$sysroot/bin/leanexport" "$sysroot/bin/leanchecker" "$sysroot/bin/con-ron" > binaries.sha256
lake env bash -c 'export LEAN_PATH="$PWD:${LEAN_PATH:-}"; exec leanexport "$@"' _ ConductorReduction -- "${roots[@]}" > ConductorReduction.ndjson
sha256sum ConductorReduction.ndjson > export-before.sha256
python3 inspect_export.py ConductorReduction.ndjson roots.txt export-inventory.json
"$sysroot/bin/leanchecker" --from-export ConductorReduction.ndjson 2>&1 | tee stock.log
grep -F 'Lean default kernel accepts the solution' stock.log
sha256sum -c export-before.sha256
"$sysroot/bin/con-ron" --verified --jobs=2 ConductorReduction.ndjson 2>&1 | tee con-ron.log
grep -E '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$' con-ron.log
sha256sum -c export-before.sha256
printf '%s  %s\n' 2f7a1dcdd01dcc805dc2f8cdba5c8f1088a1412dad93b20c4c787ffa658ef172 ConductorReduction.ndjson | sha256sum -c
