#!/usr/bin/env python3
"""Serialize local Lean development and retain each exact attempt."""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
source = Path(sys.argv[1]).resolve()
if source.suffix != '.lean' or not source.is_file():
    raise ValueError('existing Lean source required')
module = source.stem
runtime = root / 'local-env'
compiler = runtime / 'toolchain/bin/lean'
build = root / 'local-build'
build.mkdir(exist_ok=True)
with (root / 'lean-build.lock').open('a+') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S')
    attempt = root / 'local-attempts' / (stamp + '-' + module + '-' + str(os.getpid()))
    attempt.mkdir(parents=True)
    data = source.read_bytes()
    source_hash = hashlib.sha256(data).hexdigest()
    (attempt / source.name).write_bytes(data)
    staged = build / source.name
    staged.write_bytes(data)
    for suffix in ['.olean', '.olean.private', '.olean.server', '.ilean', '.ir']:
        (build / (module + suffix)).unlink(missing_ok=True)
    env = dict(os.environ)
    search = [build, root / 'accepted/analytic-upstream']
    search += sorted((runtime / 'packages').glob('*/.lake/build/lib/lean'))
    env['LEAN_PATH'] = ':'.join(map(str, search))
    env['LD_LIBRARY_PATH'] = ':'.join(map(str, [runtime / 'toolchain/lib/lean', runtime / 'toolchain/lib']))
    env['LEAN_ABORT_ON_PANIC'] = '1'
    command = [str(compiler), '-j2', '-o', str(build / (module + '.olean')), source.name]
    start = time.monotonic()
    timed_out = False
    with (attempt / 'compile.log').open('wb') as log:
        process = subprocess.Popen(command, cwd=build, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=600)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    if staged.read_bytes() != data or source.read_bytes() != data:
        raise ValueError('source changed during compilation')
    obj = build / (module + '.olean')
    receipt = {'scope': 'local development compilation; named-root audit required separately', 'module': module, 'source_sha256': source_hash, 'compiler_sha256': hashlib.file_digest(compiler.open('rb'), 'sha256').hexdigest(), 'command': command, 'lean_path': env['LEAN_PATH'], 'exit_code': code, 'timed_out': timed_out, 'elapsed_seconds': time.monotonic() - start, 'max_rss_kib': usage.ru_maxrss, 'user_seconds': usage.ru_utime, 'system_seconds': usage.ru_stime, 'major_faults': usage.ru_majflt, 'object_sha256': hashlib.file_digest(obj.open('rb'), 'sha256').hexdigest() if obj.is_file() else None, 'object_bytes': obj.stat().st_size if obj.is_file() else None, 'attempt': str(attempt)}
    (attempt / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt))
    if code != 0:
        print((attempt / 'compile.log').read_text(errors='replace')[-16000:])
    sys.exit(124 if timed_out else code)
