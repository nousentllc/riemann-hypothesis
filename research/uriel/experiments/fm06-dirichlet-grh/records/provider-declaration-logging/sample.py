"""Run one provider replay and pair process samples with flushed event-file offsets."""
import csv
import json
import os
import signal
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

GIB = 1024 ** 3


def memory_fields(path):
    fields = {}
    for line in path.read_text().splitlines():
        key, _, raw = line.partition(':')
        if raw.endswith(' kB'):
            fields[key] = int(raw.split()[0]) * 1024
    return fields


def main():
    root = Path.cwd()
    out = root / 'results'
    raw = out / 'events.ndjson'
    clock_ticks = os.sysconf('SC_CLK_TCK')
    env = dict(os.environ, MIMALLOC_GENERIC_COLLECT='1000000', LEAN_NUM_THREADS='1')
    command = [str(root / 'ReplayProbe'), str(root / 'provider.ndjson')]
    with raw.open('xb') as events, (out / 'checker.stdout').open('xb') as verdict, (out / 'samples.csv').open('x', buffering=1) as table:
        proc = subprocess.Popen(command, env=env, stdout=verdict, stderr=events)
        fields = ['utc','monotonic_s','pid','cpu_s','rss_bytes','swap_bytes','available_bytes','major_faults','log_before','log_after']
        writer = csv.DictWriter(table, fieldnames=fields)
        writer.writeheader()
        reason = 'checker exited'
        try:
            while proc.poll() is None:
                try:
                    before = raw.stat().st_size
                    clock = time.monotonic()
                    stat = Path(f'/proc/{proc.pid}/stat').read_text().rsplit(') ', 1)[1].split()
                    mem = memory_fields(Path(f'/proc/{proc.pid}/status'))
                    host = memory_fields(Path('/proc/meminfo'))
                    after = raw.stat().st_size
                    if 'VmRSS' not in mem:
                        if proc.poll() is not None:
                            break
                        time.sleep(0.1)
                        continue
                except FileNotFoundError:
                    if proc.poll() is None:
                        raise
                    break
                cpu = (int(stat[11]) + int(stat[12])) / clock_ticks
                writer.writerow(dict(utc=datetime.now(timezone.utc).isoformat(),monotonic_s=clock,
                                     pid=proc.pid,cpu_s=cpu,rss_bytes=mem['VmRSS'],swap_bytes=mem.get('VmSwap',0),
                                     available_bytes=host['MemAvailable'],major_faults=stat[9],
                                     log_before=before,log_after=after))
                if mem['VmRSS'] >= 105 * GIB or host['MemAvailable'] < 11 * GIB:
                    reason = 'memory guard'
                    break
                if cpu >= 12600:
                    reason = 'CPU observation limit'
                    break
                time.sleep(2)
        finally:
            if proc.poll() is None:
                proc.send_signal(signal.SIGTERM)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
            (out / 'exit.json').write_text(json.dumps(dict(reason=reason, returncode=proc.returncode,
               command=command, utc=datetime.now(timezone.utc).isoformat(), clock_ticks=clock_ticks),indent=2)+'\n')


if __name__ == '__main__':
    main()
