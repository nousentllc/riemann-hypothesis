"""Tie the final research results to actual Lean and export-checker receipts."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from verify import read_axioms,RANGES,STANDARD


def read(name):
    return json.loads(Path(name+'.json').read_text())


def field_from_receipts(i):
    main=f'FM06.Lower.C{i}'
    roots=[f'{main}.{n}' for n in ('closed','sound','all_blocks','row_count')]
    mods=[f'LowerClosed{i}','LowerUnified' if i>=8 else 'LowerExtended']
    all_results={}
    for m in mods:
        log=Path(m+'.log')
        if log.exists():
            a=read_axioms(log)
            for n in roots:
                if n in a:
                    all_results[n]=a[n]
    assert all(all_results[r]==STANDARD for r in roots[:3]) and all_results[roots[3]]==set()
    return roots


def digest(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('chunks',type=int,nargs='+')
    ap.add_argument('--fields',nargs='+',required=True)
    p=ap.parse_args()
    selected=sorted(set(p.chunks))
    summaries={}
    for i,(a,b) in RANGES.items():
        survey=read(f'survey{i}')
        numeric=read(f'exhaustive{i}')
        assert numeric['coverage']==b-a
        assert sum(len(f['rows']) for f in survey)==numeric['original_blocks']
        assert len({(f['x'],v['q']) for f in survey for v in f['hits']})==len(numeric['pooled_exceptions'])
        summaries[str(i)]=dict(interval=[a,b],coverage=numeric['coverage'],original_blocks=numeric['original_blocks'],
                               cutoff_groups=len(survey),pooled_exceptions=len(numeric['pooled_exceptions']),
                               actual_row_exceptions=len(numeric['row_exceptions']),
                               distinct_shortlist_candidates=sum(f['candidates'] for f in survey),
                               closed=i in selected)
    exports={}
    labels=[*p.fields,'conditional-lower']
    for label in labels:
        info=read(label+'-result')
        assert digest(label+'-export.log')==info['sha256']
        assert info['leanchecker']['exit']==0
        assert info['conron']['exit']==(2 if label=='conditional-lower' else 0)
        exports[label]=info
    covered={r for l in p.fields for r in exports[l]['roots']}
    for i in selected:
        roots=field_from_receipts(i)
        assert set(roots)<=covered
        summaries[str(i)]['lean_axioms']=sorted(STANDARD)
    if {5,6,7}<=set(selected):
        checked=read_axioms('LowerExtended.log')
        for i in (5,6,7):
            candidates={v['q'] for f in read(f'survey{i}') for v in f['hits']}
            assert all(checked[f'FM06.Lower.C{i}.Q{q}.fallback']==STANDARD for q in candidates)
    for i in (8,9):
        if i in selected:
            checked=read_axioms(f'LowerLift{i}.log')
            candidates={v['q'] for f in read(f'survey{i}') for v in f['hits']}
            assert all(checked[f'FM06.Lower.C{i}.Q{q}.fallback']==STANDARD for q in candidates)
    change=read('axiom-delta')
    remove={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in selected}
    remain=set(range(11))-set(selected)
    for name in ('bach','miller'):
        row=change[f'FM06.LowerFinal.{name}']
        assert row['removed']==sorted(remove) and row['added']==[]
        assert set(row['retained'])==STANDARD|{f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in remain}
    with Path('run-inventory.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['log','exit','elapsed_seconds','cpu_seconds_including_lookup','peak_rss_bytes','command','sha256'])
        for pth in sorted(Path().glob('*.json')):
            d=json.loads(pth.read_text())
            if not isinstance(d,dict) or not {'command','exit'}<=d.keys():continue
            log=pth.with_suffix('.log')
            where=f'development/{log.name}' if (log.stem.endswith('-initial') or log.stem=='LowerFamily10_00') else log.name
            out.writerow([where,d['exit'],d['wall_seconds'],d['cpu_seconds_including_path_lookup'],
                          d['max_rss_bytes'],json.dumps(d['command']),digest(log)])
    with Path('proof-sizes.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['module','source_bytes','source_sha256','compiled_bytes','compiled_sha256'])
        for pth in sorted(Path().glob('*.olean')):
            src=pth.with_suffix('.lean')
            out.writerow([pth.stem,src.stat().st_size,digest(src),pth.stat().st_size,digest(pth)])
    rec=dict(title='One Sieve, Many Schedules',campaign_date='2026-12-01',closed_chunk_indices=selected,
             remaining_native_chunk_indices=sorted(remain),previous_native_axioms=11,current_native_axioms=len(remain),
             original_blocks_certified=sum(v['original_blocks'] for v in summaries.values() if v['closed']),
             surveyed_moduli=sum(v['coverage'] for v in summaries.values()),chunks=summaries,
             export_labels=labels,export_sha256={d:exports[d]['sha256'] for d in labels},
             reused_axioms=sorted(STANDARD),regenerated_source_and_witness_files=len(read('regenerated-lower')),
             evidence='records/lower/REPORT.md')
    Path('campaign-results.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps({k:rec[k] for k in ('closed_chunk_indices','current_native_axioms','original_blocks_certified')}),
          flush=True)


if __name__=='__main__':
    main()
