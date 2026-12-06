"""Shared measurement and acquisition functions from the verified joint replay."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

WORK = Path.cwd()
STAGES = {}

def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def report(key, value):
    print('FM06_RECORD ' + json.dumps({key: value}, separators=(',', ':')), flush=True)


def run(*args, cwd=WORK, **kwargs):
    return subprocess.run(list(args), cwd=cwd, check=True, **kwargs)


def download(url, target, expected):
    target.parent.mkdir(parents=True, exist_ok=True)
    run('curl', '--proto', '=https', '--proto-redir', '=https', '-fsSL',
        '--retry', '5', '--retry-all-errors', '--retry-max-time', '240',
        '--connect-timeout', '12', '--speed-limit', '512', '--speed-time', '30',
        '--max-time', '120', '-o', target, url)
    if digest(target) != expected:
        raise ValueError(f'Hash mismatch for {target.name}')


def available():
    return shutil.disk_usage(WORK).free


def measure(name, command, output=None):
    before = available()
    low = before
    fds = None
    fd_access_denied = False
    all_samples_max = None
    readable_samples = denied_samples = 0
    maps_peak = None
    maps_samples = 0
    next_map_sample = 0
    started = time.monotonic()
    print('FM06_STAGE '+name,flush=True)
    with (output or WORK / f'{name}.log').open('wb') as out, (WORK / f'{name}.err').open('wb') as err:
        proc = subprocess.Popen(command, cwd=WORK, stdout=out, stderr=err)
        while True:
            low = min(low, available())
            try:
                count = len(os.listdir(f'/proc/{proc.pid}/fd'))
                readable_samples += 1
                all_samples_max = count if all_samples_max is None else max(count, all_samples_max)
                if not fd_access_denied:
                    fds = count if fds is None else max(fds, count)
            except PermissionError:
                fd_access_denied = True
                denied_samples += 1
            except FileNotFoundError:
                pass
            if name.startswith('readback') and time.monotonic() >= next_map_sample:
                next_map_sample = time.monotonic() + 1
                try:
                    with open(f'/proc/{proc.pid}/maps', 'rb') as maps:
                        seen=sum(chunk.count(b'\n') for chunk in iter(lambda: maps.read(65536), b''))
                    if seen:
                        maps_peak=max(maps_peak or 0,seen)
                        maps_samples+=1
                except (FileNotFoundError, PermissionError, ProcessLookupError):
                    pass
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                proc.returncode = os.waitstatus_to_exitcode(status)
                break
            time.sleep(.25)
    record = dict(argv=list(map(str, command)), exit=proc.returncode,
                  wall_seconds=round(time.monotonic()-started, 3),
                  user_seconds=usage.ru_utime, system_seconds=usage.ru_stime,
                  max_rss_bytes=usage.ru_maxrss*1024, sampled_process_fds=fds,
                  fd_sampling_permission_denied=fd_access_denied,
                  all_samples_max_fds=all_samples_max, readable_fd_samples=readable_samples,
                  denied_fd_samples=denied_samples,peak_sampled_maps=maps_peak,map_samples=maps_samples,
                  disk_free_start=before, disk_free_min=min(low, available()), disk_free_end=available())
    STAGES[name] = record
    report(name, record)
    if output is None:
        print((WORK/f'{name}.log').read_text()[-1800:], flush=True)
    print((WORK/f'{name}.err').read_text()[-1200:], flush=True)
    return proc.returncode


def checkout_at(url, rev, directory):
    directory.mkdir(parents=True, exist_ok=True)
    run('git', 'init', '-q', cwd=directory)
    run('git', 'remote', 'add', 'origin', url, cwd=directory)
    run('git', 'fetch', '-q', '--depth=1', 'origin', rev, cwd=directory)
    run('git', 'checkout', '-q', '--detach', 'FETCH_HEAD', cwd=directory)
    assert subprocess.check_output(['git','rev-parse','HEAD'], cwd=directory, text=True).strip()==rev
