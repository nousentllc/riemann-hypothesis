#!/usr/bin/env python3
"""Run one exact command only after the host validates its cgroup and opens its gate."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def write_json(path, value):
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(value, indent=2) + '\n')
    os.replace(tmp, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('spec', type=Path)
    args = parser.parse_args()
    spec = json.loads(args.spec.read_text())
    out = args.spec.parent
    status = {'status': 'WAITING_FOR_GATE', 'pid': os.getpid(), 'started_epoch': time.time(),
              'unit': spec['unit'], 'command': spec['command']}
    write_json(out / 'worker-status.json', status)
    deadline = time.monotonic() + 20
    while not (out / 'gate.json').exists():
        if time.monotonic() >= deadline:
            status.update(status='GATE_TIMEOUT', exit_code=125)
            write_json(out / 'worker-status.json', status)
            return 125
        time.sleep(0.05)
    gate = json.loads((out / 'gate.json').read_text())
    if gate != {'token': spec['token'], 'unit': spec['unit']}:
        status.update(status='INVALID_GATE', exit_code=125)
        write_json(out / 'worker-status.json', status)
        return 125
    env = dict(os.environ)
    env.update(spec['environment'])
    status.update(status='RUNNING', compiler_started_epoch=time.time())
    write_json(out / 'worker-status.json', status)
    with open(spec['kernel_log'], 'wb', buffering=0) as log:
        proc = subprocess.Popen(spec['command'], cwd=spec['cwd'], env=env,
                                stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        code = proc.wait()
    status.update(status='COMMAND_EXITED', exit_code=code, completed_epoch=time.time())
    write_json(out / 'worker-status.json', status)
    return code if 0 <= code <= 255 else 128 + abs(code)


if __name__ == '__main__':
    sys.exit(main())
