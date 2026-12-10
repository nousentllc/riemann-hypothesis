#!/usr/bin/env python3
"""Host-side controller for a bounded, independently checkpointed Lean service.

The service remains observable across GitHub Actions steps. The worker does not
start the compiler until exact cgroup controls have been read back successfully.
This file issues no scientific verdict: the unchanged seven-root auditor does.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import pwd
import grp
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import uuid

GIB = 1024 ** 3
PROPERTIES = ('Id', 'LoadState', 'ActiveState', 'SubState', 'Result', 'ExecMainCode', 'ExecMainStatus',
              'MainPID', 'ControlGroup', 'MemoryCurrent', 'MemoryPeak', 'MemorySwapCurrent',
              'MemorySwapPeak', 'MemoryHigh', 'MemoryMax', 'MemorySwapMax', 'CPUQuotaPerSecUSec',
              'TasksMax', 'RuntimeMaxUSec', 'TimeoutStopUSec', 'OOMPolicy', 'KillMode', 'User', 'Group')
CGROUP_FILES = ('memory.current', 'memory.peak', 'memory.high', 'memory.max',
                'memory.swap.current', 'memory.swap.peak', 'memory.swap.max', 'memory.events',
                'memory.events.local', 'memory.oom.group', 'memory.stat', 'memory.pressure', 'cpu.stat', 'cpu.max',
                'cpu.pressure', 'io.stat', 'io.pressure', 'pids.current', 'pids.max', 'cgroup.procs')


def require(value, message):
    if not value:
        raise ValueError(message)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(value, indent=2) + '\n')
    os.replace(tmp, path)


def read_text(path):
    try:
        return Path(path).read_text()
    except OSError as error:
        return {'read_error': type(error).__name__}


def command(argv, timeout=20, check=True):
    result = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
    if check and result.returncode:
        raise RuntimeError(f'{argv[0]} exited {result.returncode}: {result.stderr.strip()}')
    return result


def valid_unit(unit):
    require(re.fullmatch(r'fm06-grh-[a-z0-9-]+\.service', unit), 'unit name outside this protocol')
    return unit


def show(unit):
    valid_unit(unit)
    result = command(['systemctl', 'show', unit, '--no-pager',
                      '--property=' + ','.join(PROPERTIES)], check=False)
    props = dict(line.split('=', 1) for line in result.stdout.splitlines() if '=' in line)
    require(result.returncode == 0 or props.get('LoadState') == 'not-found', 'service property read failed')
    return props


def memory_info(text):
    return {m.group(1): int(m.group(2)) * 1024
            for line in text.splitlines()
            if (m := re.fullmatch(r'(\w+):\s+(\d+)\s+kB', line))}


def cgroup_path(props):
    group = props.get('ControlGroup', '')
    require(group.startswith('/') and '..' not in Path(group).parts, 'invalid cgroup path')
    root = Path('/sys/fs/cgroup')
    path = root / group.lstrip('/')
    require(path.resolve().is_relative_to(root.resolve()), 'cgroup escapes unified hierarchy')
    return path


def verify_limits(props, values, spec):
    require(props.get('Id') == spec['unit'], 'wrong service id')
    for key, field in [('memory.high', 'memory_high'), ('memory.max', 'memory_max'),
                       ('memory.swap.max', 'swap_max'), ('pids.max', 'tasks_max')]:
        require(str(values.get(key, '')).strip() == str(spec[field]), 'limit readback ' + key)
    quota, period = str(values.get('cpu.max', '')).split()
    require(quota != 'max' and int(quota) * 100 == int(period) * spec['cpu_percent'], 'CPU quota readback')
    require(props.get('OOMPolicy') == 'kill', 'OOM policy readback')
    require(str(values.get('memory.oom.group', '')).strip() == '1', 'group OOM policy readback')
    require(props.get('KillMode') == 'control-group', 'service termination group readback')
    user, group = props.get('User', ''), props.get('Group', '')
    uid = int(user) if user.isdecimal() else pwd.getpwnam(user).pw_uid
    gid = int(group) if group.isdecimal() else grp.getgrnam(group).gr_gid
    require(uid == spec['uid'], 'service user changed')
    require(gid == spec['gid'], 'service group changed')


def process_snapshot(pid):
    path = Path('/proc') / str(pid)
    status = read_text(path / 'status')
    fields = {}
    if isinstance(status, str):
        allowed = {'Name', 'State', 'Pid', 'PPid', 'VmPeak', 'VmSize', 'VmRSS', 'RssAnon',
                   'RssFile', 'RssShmem', 'VmSwap', 'Threads'}
        fields = {k: v.strip() for line in status.splitlines() if ':' in line
                  for k, v in [line.split(':', 1)] if k in allowed}
    return {'pid': pid, 'status': fields, 'stat': read_text(path / 'stat'), 'io': read_text(path / 'io')}


def snapshot(state):
    props = show(state['unit'])
    group = props.get('ControlGroup')
    values = {}
    if group:
        path = cgroup_path(props)
        values = {name: read_text(path / name) for name in CGROUP_FILES}
    pids = values.get('cgroup.procs', '')
    pid_values = [int(v) for v in pids.split()] if isinstance(pids, str) else []
    mem = read_text('/proc/meminfo')
    item = {'utc': datetime.now(timezone.utc).isoformat(), 'epoch': time.time(),
            'elapsed_seconds': time.monotonic() - state['started_monotonic'],
            'properties': props, 'cgroup': values,
            'meminfo': memory_info(mem) if isinstance(mem, str) else mem,
            'pressure': {name: read_text('/proc/pressure/' + name) for name in ('memory', 'cpu', 'io')},
            'vmstat': read_text('/proc/vmstat'),
            'disk_free_bytes': shutil.disk_usage(state['cwd']).free,
            'processes': [process_snapshot(pid) for pid in pid_values[:state['tasks_max']]],
            'kernel_log_bytes': Path(state['kernel_log']).stat().st_size if Path(state['kernel_log']).exists() else 0}
    return item


def terminal(props):
    return (props.get('LoadState') == 'not-found' or props.get('ActiveState') in ('failed', 'inactive') or
            (props.get('ActiveState') == 'active' and props.get('SubState') == 'exited'))


def stop_unit(unit):
    valid_unit(unit)
    result = command(['sudo', '-n', 'systemctl', 'stop', unit], timeout=40, check=False)
    props = show(unit)
    require(terminal(props), 'service is not stopped')
    return {'stop_exit': result.returncode, 'stop_stderr': result.stderr, 'properties': props}


def save_checkpoint(out, item):
    write_json(out / 'last-snapshot.json', item)
    with (out / 'samples.jsonl').open('a') as stream:
        stream.write(json.dumps(item, separators=(',', ':')) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    state = json.loads((out / 'state.json').read_text())
    kernel = Path(state['kernel_log'])
    if kernel.exists():
        with kernel.open('rb') as src:
            src.seek(max(0, kernel.stat().st_size - 65536))
            (out / 'kernel-tail.log').write_bytes(src.read())
    resource = Path(state['resource_log'])
    if resource.exists():
        shutil.copy2(resource, out / 'resource-current.log')


def start(args):
    out = args.out.resolve()
    require(not (out / 'state.json').exists(), 'state already exists; do not reuse a service receipt')
    require(Path('/sys/fs/cgroup/cgroup.controllers').exists(), 'unified cgroup hierarchy unavailable')
    out.mkdir(parents=True, exist_ok=True)
    unit = valid_unit(args.unit)
    require(command(['systemctl', 'show', unit, '--property=LoadState', '--value'], check=False).stdout.strip() == 'not-found',
            'service name already exists')
    environment = {name: os.environ[name] for name in
                   ('PATH', 'HOME', 'LEAN_PATH', 'LEAN_ABORT_ON_PANIC', 'MATHLIB_CACHE_GET_URL')
                   if name in os.environ}
    require('PATH' in environment, 'missing original executable search path')
    spec = {'unit': unit, 'token': uuid.uuid4().hex, 'uid': os.getuid(), 'gid': os.getgid(),
            'cwd': str(args.cwd.resolve()), 'command': args.command, 'environment': environment,
            'kernel_log': str(args.kernel_log.resolve()), 'resource_log': str(args.resource_log.resolve()),
            'memory_high': args.memory_high, 'memory_max': args.memory_max, 'swap_max': args.swap_max,
            'cpu_percent': args.cpu_percent, 'tasks_max': args.tasks_max,
            'runtime_seconds': args.runtime_seconds, 'started_monotonic': time.monotonic(),
            'started_epoch': time.time(), 'host_low_memory_samples': 0, 'guard_reason': None}
    require(spec['command'], 'missing compiler command')
    require(0 < spec['memory_high'] <= spec['memory_max'], 'invalid memory bounds')
    write_json(out / 'state.json', spec)
    worker = Path(__file__).with_name('guarded_worker.py').resolve()
    props = [f'MemoryHigh={spec["memory_high"]}', f'MemoryMax={spec["memory_max"]}',
             f'MemorySwapMax={spec["swap_max"]}', f'CPUQuota={spec["cpu_percent"]}%',
             f'TasksMax={spec["tasks_max"]}', f'RuntimeMaxSec={spec["runtime_seconds"]}',
             'TimeoutStopSec=15', 'KillMode=control-group', 'OOMPolicy=kill',
             'MemoryAccounting=yes', 'CPUAccounting=yes', 'IOAccounting=yes', 'Nice=10']
    argv = ['sudo', '-n', 'systemd-run', '--quiet', '--service-type=exec', '--remain-after-exit',
            '--unit=' + unit, '--uid=' + str(spec['uid']), '--gid=' + str(spec['gid']),
            '--working-directory=' + spec['cwd']]
    argv += ['--property=' + p for p in props]
    argv += ['/usr/bin/python3', str(worker), str(out / 'state.json')]
    write_json(out / 'launch-command.json', argv)
    try:
        result = command(argv, timeout=25)
        (out / 'service-launch.log').write_text(result.stdout + result.stderr)
        observed = snapshot(spec)
        verify_limits(observed['properties'], observed['cgroup'], spec)
        require(observed['properties'].get('SubState') == 'running', 'service did not reach gated worker')
        write_json(out / 'limits-verdict.json', {'status': 'PASS', 'scope': 'resource-control readback only',
                   'unit': unit, 'properties': observed['properties'], 'cgroup': observed['cgroup']})
        save_checkpoint(out, observed)
        write_json(out / 'gate.json', {'token': spec['token'], 'unit': unit})
        print(json.dumps({'status': 'STARTED', 'unit': unit, 'resource_limits_verified': True}), flush=True)
    except Exception as error:
        spec['guard_reason'] = 'START_OR_LIMIT_READBACK_FAILED'
        write_json(out / 'state.json', spec)
        write_json(out / 'start-error.json', {'type': type(error).__name__, 'message': str(error)})
        try:
            write_json(out / 'start-error-stop.json', stop_unit(unit))
        except Exception as stop_error:
            write_json(out / 'start-error-stop.json', {'error': str(stop_error)})
        raise


def observe(args):
    out = args.out.resolve()
    state = json.loads((out / 'state.json').read_text())
    deadline = time.monotonic() + args.seconds
    last_heartbeat = 0.0
    while True:
        item = snapshot(state)
        save_checkpoint(out, item)
        if terminal(item['properties']):
            print(json.dumps({'status': 'TERMINAL', 'properties': item['properties']}), flush=True)
            return
        available = item['meminfo'].get('MemAvailable') if isinstance(item['meminfo'], dict) else None
        state['host_low_memory_samples'] = state.get('host_low_memory_samples', 0) + 1 if available is not None and available < GIB else 0
        reason = None
        if available is not None and available < GIB // 2:
            reason = 'HOST_MEMORY_EMERGENCY_GUARD'
        elif state['host_low_memory_samples'] >= 3:
            reason = 'HOST_MEMORY_SUSTAINED_GUARD'
        elif item['disk_free_bytes'] < 2 * GIB:
            reason = 'HOST_DISK_GUARD'
        elif item['elapsed_seconds'] > state['runtime_seconds'] + 20:
            reason = 'HOST_WALL_GUARD'
        if reason:
            state['guard_reason'] = reason
            write_json(out / 'state.json', state)
            write_json(out / 'guard-stop.json', stop_unit(state['unit']))
            save_checkpoint(out, snapshot(state))
            print(json.dumps({'status': 'GUARD_STOPPED', 'reason': reason}), flush=True)
            return
        write_json(out / 'state.json', state)
        now = time.monotonic()
        if now - last_heartbeat >= 30:
            print(json.dumps({'status': 'RUNNING', 'elapsed_seconds': round(item['elapsed_seconds'], 2),
                   'host_available_bytes': available, 'cgroup_memory': item['cgroup'].get('memory.current'),
                   'cgroup_swap': item['cgroup'].get('memory.swap.current'),
                   'kernel_log_bytes': item['kernel_log_bytes']}), flush=True)
            last_heartbeat = now
        if now >= deadline:
            print(json.dumps({'status': 'WINDOW_COMPLETE', 'unit': state['unit']}), flush=True)
            return
        time.sleep(min(5, max(0.05, deadline - now)))


def finish(args):
    out = args.out.resolve()
    state = json.loads((out / 'state.json').read_text())
    item = snapshot(state)
    save_checkpoint(out, item)
    worker = json.loads((out / 'worker-status.json').read_text()) if (out / 'worker-status.json').exists() else None
    limits = json.loads((out / 'limits-verdict.json').read_text()) if (out / 'limits-verdict.json').exists() else None
    props = item['properties']
    success = (terminal(props) and state.get('guard_reason') is None and props.get('Result') == 'success'
               and props.get('ExecMainStatus') == '0' and worker is not None
               and worker.get('status') == 'COMMAND_EXITED' and worker.get('exit_code') == 0
               and limits is not None and limits.get('status') == 'PASS' and limits.get('unit') == state['unit'])
    result = {'status': 'PASS' if success else 'NOT_ACCEPTED', 'scope': 'bounded compiler process only; theorem audit is separate',
              'unit': state['unit'], 'guard_reason': state.get('guard_reason'), 'properties': props,
              'worker': worker, 'limits_sha256': hashlib.sha256((out / 'limits-verdict.json').read_bytes()).hexdigest()
              if (out / 'limits-verdict.json').exists() else None}
    journal = command(['sudo', '-n', 'journalctl', '--no-pager', '--unit=' + state['unit'],
                       '--lines=120', '--output=short-precise'], check=False)
    (out / 'service-journal.log').write_text(journal.stdout + journal.stderr)
    write_json(out / 'process-verdict.json', result)
    print(json.dumps(result, indent=2))
    return 0 if success else 1


def cleanup(args):
    out = args.out.resolve()
    if not (out / 'state.json').exists():
        print(json.dumps({'status': 'NO_SERVICE_CREATED'}))
        return 0
    state = json.loads((out / 'state.json').read_text())
    journal = command(['sudo', '-n', 'journalctl', '--no-pager', '--unit=' + state['unit'],
                       '--lines=120', '--output=short-precise'], check=False)
    (out / 'service-journal-before-cleanup.log').write_text(journal.stdout + journal.stderr)
    result = stop_unit(state['unit'])
    write_json(out / 'service-cleanup.json', result)
    command(['sudo', '-n', 'systemctl', 'reset-failed', state['unit']], check=False)
    print(json.dumps({'status': 'STOPPED', 'unit': state['unit']}))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode', required=True)
    start_p = sub.add_parser('start')
    start_p.add_argument('--out', type=Path, required=True)
    start_p.add_argument('--unit', required=True)
    start_p.add_argument('--cwd', type=Path, required=True)
    start_p.add_argument('--kernel-log', type=Path, required=True)
    start_p.add_argument('--resource-log', type=Path, required=True)
    start_p.add_argument('--memory-high', type=int, default=12 * GIB)
    start_p.add_argument('--memory-max', type=int, default=13 * GIB)
    start_p.add_argument('--swap-max', type=int, default=4 * GIB)
    start_p.add_argument('--cpu-percent', type=int, default=200)
    start_p.add_argument('--tasks-max', type=int, default=128)
    start_p.add_argument('--runtime-seconds', type=int, default=1235)
    start_p.add_argument('command', nargs=argparse.REMAINDER)
    observe_p = sub.add_parser('observe')
    observe_p.add_argument('--out', type=Path, required=True)
    observe_p.add_argument('--seconds', type=float, default=200)
    for name in ('finish', 'cleanup'):
        p = sub.add_parser(name)
        p.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    if args.mode == 'start' and args.command and args.command[0] == '--':
        args.command = args.command[1:]
    return {'start': start, 'observe': observe, 'finish': finish, 'cleanup': cleanup}[args.mode](args) or 0


if __name__ == '__main__':
    sys.exit(main())
