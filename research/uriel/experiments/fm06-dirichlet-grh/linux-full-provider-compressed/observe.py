"""Measure physical occupancy outside a sparse compressed replay volume."""
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time


def measure(phase, started, process_status=None):
    image = Path('provider.btrfs').stat()
    stream = Path('volume/provider.ndjson')
    result = dict(
        phase=phase,
        wall_seconds=round(time.monotonic() - started, 3),
        physical_free_bytes=shutil.disk_usage('.').free,
        inner_volume_free_bytes=shutil.disk_usage('volume').free,
        sparse_image_allocated_bytes=image.st_blocks * 512,
        logical_stream_bytes=stream.stat().st_size if stream.exists() else 0,
        process_status=process_status,
    )
    print('FM06_STORAGE ' + json.dumps(result, separators=(',', ':')), flush=True)
    return result


def main():
    started = time.monotonic()
    measure('start', started)
    with subprocess.Popen(['python3', '-u', 'full_provider.py'], cwd='volume', start_new_session=True) as job:
        while job.poll() is None:
            try:
                job.wait(timeout=45)
            except subprocess.TimeoutExpired:
                sample = measure('progress', started)
                if sample['physical_free_bytes'] < 2**30:
                    measure('physical-disk-guard', started)
                    try:
                        os.killpg(job.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    break
        status = job.wait()
    measure('end', started, status)
    return status if status >= 0 else 128 - status


if __name__ == '__main__':
    raise SystemExit(main())
