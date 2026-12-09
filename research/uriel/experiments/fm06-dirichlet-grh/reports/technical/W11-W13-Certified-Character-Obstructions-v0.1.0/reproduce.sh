#!/usr/bin/env bash
set -euo pipefail
dest="$1"
mkdir "$dest"
dest="$(cd "$dest" && pwd)"
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
cp -a proof "$dest/proof"
cp -a pilot "$dest/pilot"
cd "$dest/proof"
cp lake-manifest.json expected-lake-manifest.json
lean --version | tee lean-version.log
grep -E 'version 4\.35\.0(,| |$)' lean-version.log
lake update 2>&1 | tee lake-update.log
python3 - <<'PY'
import json, subprocess
def pins(p):
    return {x["name"]:(x.get("url"),x["rev"]) for x in json.load(open(p))["packages"] if x.get("type")=="git"}
expected=pins("expected-lake-manifest.json")
if expected!=pins("lake-manifest.json"):raise ValueError("dependency manifest mismatch")
for name,(_,rev) in expected.items():
    if subprocess.check_output(["git","-C",".lake/packages/"+name,"rev-parse","HEAD"],text=True).strip()!=rev:raise ValueError(name)
PY
lake exe cache get
lake build FM06
lake env lean W06Audit.lean 2>&1 | tee w06-kernel.log
python3 - <<'PY'
import runpy
from pathlib import Path
runpy.run_path("w06-audit.py")["parse"](Path("w06-kernel.log").read_text())
PY
lake env lean -o ConductorReduction.olean ConductorReduction.lean 2>&1 | tee kernel.log
python3 w07-audit.py . 448121ad0e29a5a77983471d1b3dc7456d7f6ae0 68dba3d957f0f81198152d047c25669e85f87409 68eade1dc61b436d08244849ecdca00a4fb896d1
cp verdict.json w07-verdict.json
lake env bash -c 'export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD:${LEAN_PATH:-}"; exec lean -o CertificateBridge.olean CertificateBridge.lean' 2>&1 | tee kernel.log
python3 w11-audit.py . 5ee7a74ba404b304e390f6738fa066e236e9f7d2 5d0e094255d4db89dd9a950589b97367706acf77 99bda1f20340714c39c00ba5da131b37b7086626
cp verdict.json w11-verdict.json
lake env bash -c 'export LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD:${LEAN_PATH:-}"; exec lean CoordinateRank.lean' 2>&1 | tee kernel.log
python3 w12-audit.py . e2760f6e3e5e3c4e859bb6d5fc6d928387957215 a5ad6fb6f93a3f19cbe42403a1ee763ef73752c9 387e939beabf997dd4f612cc32aa6e6713a27a43
cp verdict.json w12-verdict.json
cd "$dest/pilot"
for y in 7 13 31 47; do g++ -std=c++17 -O2 -pthread -DCUTOFF="$y" harness.cpp -o "full-$y"; done
python3 -u pilot.py --out "$dest/pilot-results" --harness-dir "$PWD"
cd "$dest/pilot-results"
echo '0f0e2132a8b748e882db564123def1af8c236116a074cd122f8d4b67fffa1842  certificates.jsonl' | sha256sum -c
