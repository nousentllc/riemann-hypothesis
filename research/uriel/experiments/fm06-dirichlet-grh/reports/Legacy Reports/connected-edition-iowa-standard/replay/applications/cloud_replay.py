"""Resume the pinned provider replay at completed stages on a dedicated Linux VM."""
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import time

import full_provider as provider

PINS = provider.PINS
WORK = provider.WORK
STATE = WORK / 'checkpoints'
STREAM = WORK / 'provider.ndjson'
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']


def save(name, value):
    record = {'time_unix': time.time(), 'value': value}
    target = STATE / (name + '.json')
    tmp = target.with_suffix('.tmp')
    tmp.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    tmp.replace(target)
    provider.report(name, value)


def saved(name):
    target = STATE / (name + '.json')
    return json.loads(target.read_text())['value'] if target.exists() else None


def assert_host():
    if sys.flags.optimize:
        raise RuntimeError('Python optimization would suppress proof-audit assertions')
    if platform.system() != 'Linux' or platform.machine() != 'x86_64':
        raise RuntimeError('Requires an x86_64 Linux VM')
    if os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted':
        raise RuntimeError('Requires a dedicated Linux VM')
    if int(provider.MAP_LIMIT.read_text()) < provider.MAP_RETEST:
        raise RuntimeError('Set vm.max_map_count to at least 1048576 on this VM')


def restore_paths():
    os.environ['PATH'] = str(provider.TOOLS) + os.pathsep + os.environ['PATH']
    os.environ['LEAN_NUM_THREADS'] = '1'
    lib = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                  cwd=provider.MATH, text=True).strip()
    paths = [provider.OVERLAY, WORK, *[(provider.MATH / p).resolve()
                                      for p in lib.split(os.pathsep) if p]]
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, paths))


def validate_readback(text):
    root = re.escape(PINS['target'])
    if not re.search(r'^' + root + r'\s*:\s*' + re.escape(PINS['type_name']) + r'\s*$', text, re.M):
        raise ValueError('Missing exact theorem type')
    match = re.search(r"^'" + root + r"' depends on axioms:\s*\[([^\]]*)\]", text, re.M)
    if not match or sorted(x.strip() for x in match[1].split(',')) != AXIOMS:
        raise ValueError('Unexpected axiom list for the theorem')
    return {'target': PINS['target'], 'type_name': PINS['type_name'], 'axioms': AXIOMS}


def export():
    facts = saved('audited-stream')
    if facts:
        if STREAM.stat().st_size != facts['bytes'] or provider.digest(STREAM) != facts['sha256']:
            raise ValueError('Saved stream changed since its audit')
        return facts
    if not saved('export-finished'):
        partial = WORK / 'provider.partial'
        if partial.exists():
            provider.report('restarting_partial_export', {'bytes': partial.stat().st_size})
        status = provider.measure('export', ['leanexport', PINS['module'], '--', PINS['target']], partial)
        if status:
            provider.report('partial_export', {'exit': status, 'bytes': partial.stat().st_size})
            raise RuntimeError('Exporter failed')
        partial.replace(STREAM)
        save('export-finished', {'bytes': STREAM.stat().st_size})
    facts = provider.audit(STREAM, PINS['target'], AXIOMS)
    STREAM.chmod(0o444)
    save('audited-stream', facts)
    return facts


def check(name, command, pattern, stream_hash):
    previous = saved(name + '-verdict')
    if previous and previous['accepted'] and previous['sha256'] == stream_hash:
        return True
    exit_code = provider.measure(name, command)
    match = re.search(pattern, (WORK / (name + '.log')).read_text(), re.M)
    accepted = exit_code == 0 and bool(match)
    record = {'accepted': accepted, 'exit': exit_code, 'sha256': stream_hash,
              'verdict': match[0] if match else None}
    save(name + '-verdict', record)
    return accepted


def replay():
    assert_host()
    STATE.mkdir(exist_ok=True)
    source = Path(__file__).resolve().parent
    identity = {name: provider.digest(source / name) for name in
                ('inputs.json', 'benchmark_helpers.py', 'full_provider.py', 'cloud_replay.py')}
    if provider.digest(WORK / 'inputs.json') != identity['inputs.json']:
        raise ValueError('Working pins differ from the launch package')
    if saved('bootstrap') is None:
        provider.bootstrap()
        save('bootstrap', identity)
    elif saved('bootstrap') != identity:
        raise ValueError('Saved checkpoint belongs to different inputs')
    else:
        restore_paths()
    if saved('cache') is None:
        provider.restore(provider.read_manifest())
        save('cache', {'verified_modules': PINS['project_imports'],
                       'manifest_sha256': PINS['cache_manifest_sha256']})
    if saved('provider-readback') is None:
        save('provider-readback', validate_readback(provider.readback_full()))
    facts = export()
    stock = check('leanchecker', ['leanchecker', '--from-export', STREAM.name],
                  r'^.*Lean default kernel accepts the solution.*$', facts['sha256'])
    independent = check('conron', ['con-ron', '--verified', '--jobs=2', STREAM.name],
                        r'^con-ron: accepted \d+ declarations \(--verified\)$', facts['sha256'])
    if provider.digest(STREAM) != facts['sha256']:
        raise ValueError('Stream digest changed during independent replay')
    save('acceptance', {'leanchecker': stock, 'conron_verified': independent,
                        'stream_sha256': facts['sha256'], 'root': PINS['target']})
    if not (stock and independent):
        raise SystemExit(2)


if __name__ == '__main__':
    assert_host()
    provider.main(replay)
