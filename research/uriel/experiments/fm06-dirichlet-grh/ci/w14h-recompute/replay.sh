#!/usr/bin/env bash
set -euo pipefail
out="$1"; cfg="$2"; control="$3"
replay="$out/replay"; mkdir -p "$replay/bin"
python3 - "$control/roots.json" "$cfg" "$out" <<'PY'
import json, sys, pathlib, hashlib
c=next(x for x in json.load(open(sys.argv[1])) if x["key"]==sys.argv[2])
p=pathlib.Path(sys.argv[3]); v=json.loads((p/c["verdict"]).read_text())
assert v["status"]=="PASS"
assert v["source_sha256"]==c["source"], (v["source_sha256"],c["source"])
assert set(v["roots"])<=set(c["roots"])
(p/"replay/roots.txt").write_text("\n".join(c["roots"])+"\n")
(p/"replay/scope.json").write_text(json.dumps(c,indent=2)+"\n")
PY
mapfile -t roots < "$replay/roots.txt"
module=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["module"])' "$replay/scope.json")
sysroot="$(lean --print-prefix)"
for b in lean leanexport leanchecker con-ron; do cp -L "$sysroot/bin/$b" "$replay/bin/$b"; done
(cd "$replay" && sha256sum bin/* > binaries.sha256)
lean --version > "$replay/lean-version.txt"
grep -E 'version 4\.35\.0(,| |$)' "$replay/lean-version.txt"
stream="$replay/proof.ndjson"
# Preserve exact bytes used by both checkers; do not substitute a receipt.
 /usr/bin/time -v -o "$replay/export.time" lake env leanexport "$module" -- "${roots[@]}" > "$stream" 2> "$replay/export.stderr"
(cd "$replay" && sha256sum proof.ndjson > export.sha256)
python3 "$control/inspect_export.py" "$stream" "$replay/roots.txt" "$replay/export-inventory.json"
 /usr/bin/time -v -o "$replay/stock.time" "$sysroot/bin/leanchecker" --from-export "$stream" 2>&1 | tee "$replay/stock.log"
grep -F 'Lean default kernel accepts the solution' "$replay/stock.log"
(cd "$replay" && sha256sum -c export.sha256)
 /usr/bin/time -v -o "$replay/con-ron.time" "$sysroot/bin/con-ron" --verified --jobs=2 "$stream" 2>&1 | tee "$replay/con-ron.log"
grep -E '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$' "$replay/con-ron.log"
(cd "$replay" && sha256sum -c export.sha256)
# Compress only after both checkers accept identical uncompressed bytes.
zstd -q -T2 -3 "$stream" -o "$replay/proof.ndjson.zst"
zstd -q -t "$replay/proof.ndjson.zst"
test "$(zstd -q -dc "$replay/proof.ndjson.zst" | sha256sum | cut -d' ' -f1)" = "$(cut -d' ' -f1 "$replay/export.sha256")"
rm "$stream"
printf '%s\n' 'status=PASS' 'stock_replay=accepted' 'con_ron_verified=accepted' 'compressed_roundtrip=verified' > "$replay/REPLAY-VERDICT.txt"
(cd "$replay" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
cat "$replay/REPLAY-VERDICT.txt" >> "$GITHUB_STEP_SUMMARY"
