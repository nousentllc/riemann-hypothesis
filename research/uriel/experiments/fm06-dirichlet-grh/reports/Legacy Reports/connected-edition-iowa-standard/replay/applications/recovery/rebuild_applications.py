"""Validate a private two-root proof delta using its mixed archive, without storing an expanded proof."""
import argparse
import bisect
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading

CHUNK = 1 << 20


def parse_plan(path):
    spans = []
    cursor = 0
    for line in path.read_text().splitlines():
        flag, lo, hi, start, end = line.split()
        lo, hi, start, end = map(int, (lo, hi, start, end))
        if lo != cursor or hi <= lo or flag not in ('L','P'):
            raise ValueError('Invalid recovery plan')
        if flag == 'P':
            if end <= start or start < 0:
                raise ValueError('Invalid reference span')
            spans.append((start,end))
        cursor = hi
    return spans, cursor


def make_order(spans):
    # The heaviest increasing, non-overlapping chain can be read in one forward pass.
    coords = sorted({v for bounds in spans for v in bounds})
    tree = [(0,-1)] * (len(coords)+1)
    parents = []
    best = (0,-1)
    for index, (start,end) in enumerate(spans):
        i = bisect.bisect_right(coords, start)
        previous = (0,-1)
        while i:
            previous = max(previous,tree[i])
            i -= i & -i
        parents.append(previous[1])
        value = (previous[0]+end-start, index)
        best = max(best, value)
        i = bisect.bisect_left(coords, end)+1
        while i < len(tree):
            tree[i] = max(value,tree[i])
            i += i & -i
    sequential = set()
    index = best[1]
    while index >= 0:
        sequential.add(index)
        index = parents[index]
    cached = []
    for lo, hi in sorted(span for i,span in enumerate(spans) if i not in sequential):
        if cached and lo <= cached[-1][1]:
            cached[-1][1] = max(cached[-1][1],hi)
        else:
            cached.append([lo,hi])
    return sequential,cached


def copy(stream, length, destination=None):
    while length:
        data = stream.read(min(CHUNK,length))
        if not data:
            raise EOFError('Incomplete reference stream')
        if destination is not None:
            destination.write(data)
        length -= len(data)


def decompress(path):
    return subprocess.Popen(['zstd','-qdc','--',str(path)],stdout=subprocess.PIPE)


def close_prefix(decoder):
    decoder.stdout.close()
    status = decoder.wait()
    # zstd may report a closed pipe when only a prefix of the valid reference was needed.
    if status not in (0,-13,141,1):
        raise RuntimeError(f'Reference decompressor exited {status}')


def feed_reference(base, spans, target, scratch):
    sequential, cached = make_order(spans)
    cache_size = sum(b-a for a,b in cached)
    if shutil.disk_usage(scratch).free < cache_size + (1<<30):
        raise ValueError(f'Scratch space required: {cache_size:,} bytes plus 1 GiB reserve')
    with tempfile.TemporaryFile(dir=scratch) as store:
        locations = []
        if cached:
            dec = decompress(base)
            try:
                pos = 0
                for lo,hi in cached:
                    copy(dec.stdout,lo-pos)
                    locations.append(store.tell())
                    copy(dec.stdout,hi-lo,store)
                    pos = hi
            finally:
                close_prefix(dec)
        starts = [c[0] for c in cached]
        dec = decompress(base)
        try:
            pos = 0
            for index,(lo,hi) in enumerate(spans):
                if index in sequential:
                    copy(dec.stdout,lo-pos)
                    copy(dec.stdout,hi-lo,target)
                    pos = hi
                else:
                    index_in_cache = bisect.bisect_right(starts,lo)-1
                    if index_in_cache < 0 or cached[index_in_cache][1] < hi:
                        raise ValueError('Missing cached reference span')
                    store.seek(locations[index_in_cache] + lo-starts[index_in_cache])
                    copy(store,hi-lo,target)
        finally:
            close_prefix(dec)
    return cache_size


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base',type=Path,required=True)
    p.add_argument('--delta',type=Path,required=True)
    p.add_argument('--plan',type=Path,required=True)
    p.add_argument('--decoder',type=Path,required=True)
    p.add_argument('--scratch',type=Path,required=True)
    p.add_argument('--sha256',required=True)
    p.add_argument('--receipt',type=Path,required=True)
    args = p.parse_args()
    spans,expected_size = parse_plan(args.plan)
    base_read,base_write = os.pipe()
    errors = []
    cache = []
    def feed():
        with os.fdopen(base_write,'wb') as pipe:
            try:
                cache.append(feed_reference(args.base,spans,pipe,args.scratch))
            except Exception as error:
                errors.append(error)
    with decompress(args.delta) as patch:
        with subprocess.Popen([str(args.decoder.resolve()),'decode-ordered',f'/dev/fd/{base_read}'],
                              stdin=patch.stdout,stdout=subprocess.PIPE,pass_fds=[base_read]) as decoder:
            os.close(base_read)
            patch.stdout.close()
            thread = threading.Thread(target=feed)
            thread.start()
            digest = hashlib.sha256()
            size = 0
            while data := decoder.stdout.read(4*CHUNK):
                digest.update(data)
                size += len(data)
            status = decoder.wait()
            thread.join()
        patch_status = patch.wait()
    if errors:
        raise errors[0]
    if status or patch_status or digest.hexdigest()!=args.sha256 or size!=expected_size:
        raise ValueError('Reconstructed proof failed the full-stream integrity check')
    record = dict(uncompressed_sha256=digest.hexdigest(),uncompressed_bytes=size,
                  cached_reference_bytes=cache[0],method='ordered mixed-proof reconstruction')
    args.receipt.write_text(json.dumps(record,indent=2)+'\n')


if __name__ == '__main__':
    main()
