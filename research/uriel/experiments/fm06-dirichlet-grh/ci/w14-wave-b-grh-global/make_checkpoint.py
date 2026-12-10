#!/usr/bin/env python3
"""Copy bounded preflight/recovery evidence before the heavy compile starts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('accepted',type=Path)
    parser.add_argument('phase',choices=('preflight','precompile'))
    args=parser.parse_args()
    dest=args.receipt/'checkpoints'/args.phase
    dest.mkdir(parents=True,exist_ok=False)
    for p in args.receipt.iterdir():
        if p.is_file() and p.suffix in ('.json','.log','.lean','.py','.txt','.csv'):
            if p.stat().st_size<=2*1024**2:shutil.copy2(p,dest/p.name)
    for name in ['fresh-bridge','resource-controls']:
        src=args.receipt/name
        if src.is_dir():shutil.copytree(src,dest/name)
    targets=['accepted-recovery.json','analytic-recovery.json','environment-receipt.json',
             'foundation-comparison.json','production-match.json','analytic.metadata.json']
    for name in targets:
        p=args.accepted/name
        if p.is_file():
            (dest/'accepted').mkdir(exist_ok=True)
            shutil.copy2(p,dest/'accepted'/name)
    p=args.receipt/'producer-recovery/recovery-receipt.json'
    if p.is_file():shutil.copy2(p,dest/'producer-recovery-receipt.json')
    (dest/'CHECKPOINT-SCOPE.json').write_text(json.dumps({'phase':args.phase,'run_id':os.environ.get('GITHUB_RUN_ID'),
        'attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'source_commit':os.environ.get('GITHUB_SHA'),
        'full_global_acceptance':False,'scope':'Early compatibility/recovery/resource-control evidence only; final global compilation and seven-root audit remain separate.'},indent=2)+'\n')
    lines=[]
    for p in sorted(dest.rglob('*')):
        if p.is_file():lines.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(dest).as_posix())
    (dest/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
    print(json.dumps({'phase':args.phase,'files':len(lines),'path':str(dest)}))


if __name__=='__main__':main()
