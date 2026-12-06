#!/bin/bash
# Run inside the existing application workspace after both byte identities are known.
set -euo pipefail
cd /srv/fm06-applications
test -f pure-receipts/materialized.json
test -f application-receipts/stream-audit.json
test ! -e three-axiom.delta.zst
test ! -e delta-receipt.json
test -s joint-dense.landmarks
work=$(mktemp -d --tmpdir=. delta-work.XXXXXXXX)
timed() {
    local receipt=$1
    shift
    python3 -B -c 'import os,resource,subprocess,sys,time; start=time.monotonic(); p=subprocess.run(sys.argv[2:]); usage=resource.getrusage(resource.RUSAGE_CHILDREN); open(sys.argv[1],"w").write(f"seconds={time.monotonic()-start:.3f} peak_kib={usage.ru_maxrss}\n"); sys.exit(p.returncode)' "$receipt" "$@"
}
base=applications.ndjson
target=three-axiom.ndjson
raw_bytes=$(stat -c %s "$target")
./proof_landmarks dense < "$target" > "$work/pure.landmarks"
python3 -B plan_recovery.py joint-dense.landmarks "$work/pure.landmarks" "$raw_bytes" "$work/recovery.plan"
timed "$work/encode.time" ./proof_delta encode "$base" "$work/recovery.plan" < "$target" | zstd -q -7 -T1 -o "$work/recovery.zst"
zstd -qdc "$work/recovery.zst" | timed "$work/decode.time" ./proof_delta decode "$base" | sha256sum > "$work/recovered.sha"
python3 -B - "$work" <<'PY'
import datetime,hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
audit=json.loads(pathlib.Path('pure-receipts/audit.json').read_text())
mixed=json.loads(pathlib.Path('application-receipts/stream-audit.json').read_text())
restored=(p/'recovered.sha').read_text().split()[0]
if restored!=audit['sha256']:raise ValueError('Reconstructed pure stream digest differs from its structural audit')
result=dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),base_sha256=mixed['sha256'],
    uncompressed_bytes=audit['bytes'],uncompressed_sha256=restored,delta_sha256=digest(p/'recovery.zst'),
    delta_bytes=(p/'recovery.zst').stat().st_size,plan_bytes=(p/'recovery.plan').stat().st_size,
    plan_sha256=digest(p/'recovery.plan'),encode=(p/'encode.time').read_text().strip(),
    decode=(p/'decode.time').read_text().strip(),source_sha256={n:digest(pathlib.Path(n)) for n in
        ['proof_delta.cc','proof_landmarks.cc','plan_recovery.py','archive_delta.sh']})
(p/'recovery.zst').rename('three-axiom.delta.zst')
(p/'recovery.plan').rename('three-axiom.plan')
(p/'receipt.tmp').write_text(json.dumps(result,indent=2)+'\n')
(p/'receipt.tmp').rename('delta-receipt.json')
PY
