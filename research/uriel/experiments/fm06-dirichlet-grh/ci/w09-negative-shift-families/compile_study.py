#!/usr/bin/env python3
"""Compile all independent modules; retain each failure and exact resource log."""
import hashlib
import json
from pathlib import Path
import subprocess
import shutil
import sys
import time


def main():
    out = Path(sys.argv[1]).resolve()
    protocol = json.loads((out / 'protocol.json').read_text())
    targets = [r for m in protocol['modules'] for r in m['roots']]
    (out / 'targets.txt').write_text('\n'.join(targets) + '\n')
    audit_text = ''.join('import ' + m['name'] + '\n' for m in protocol['modules']) + '\n' + \
        ''.join('#check ' + r + '\n#print axioms ' + r + '\n' for r in targets)
    (out / 'W09ContinuationAudit.lean').write_text(audit_text)
    records = []
    modules = [m['name'] for m in protocol['modules']]
    for name in modules + ['W09ContinuationAudit']:
        if name == 'W09ContinuationAudit' and any(x['exit_code'] != 0 for x in records):
            records.append({'name': name, 'exit_code': None, 'status': 'SKIPPED_DEPENDENCY_FAILURE'})
            break
        source = out / (name + '.lean')
        before = hashlib.sha256(source.read_bytes()).hexdigest()
        local_source = Path.cwd() / source.name
        if source != local_source:
            shutil.copy2(source, local_source)
        for suffix in ['.olean', '.olean.private', '.olean.server', '.olean.sig', '.ir']:
            (out / (name + suffix)).unlink(missing_ok=True)
        command = ['/usr/bin/time', '-v', '-o', str(out / (name + '-resource.log')),
                   'timeout', '--kill-after=15', '600', 'lake', 'env', 'lean', '-j2',
                   '-o', str(out / (name + '.olean')), local_source.name]
        start = time.monotonic()
        with (out / (name + '.log')).open('w') as log:
            result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        if hashlib.sha256(source.read_bytes()).hexdigest() != before:
            raise ValueError('source changed during compilation: ' + name)
        if hashlib.sha256(local_source.read_bytes()).hexdigest() != before:
            raise ValueError('compiler input changed during compilation: ' + name)
        record = {'name': name, 'exit_code': result.returncode,
                  'elapsed_seconds': time.monotonic() - start, 'source_sha256': before,
                  'command': command}
        records.append(record)
        print(json.dumps(record), flush=True)
        print((out / (name + '.log')).read_text(), flush=True)
    status = 'PASS' if all(x['exit_code'] == 0 for x in records) else 'FAIL'
    (out / 'compile-summary.json').write_text(json.dumps({'status': status, 'modules': records}, indent=2) + '\n')
    return 0 if status == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
