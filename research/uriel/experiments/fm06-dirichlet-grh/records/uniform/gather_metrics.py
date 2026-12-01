"""Collect verified proof receipts and preserve each target's observed trust boundary."""
import csv
import hashlib
import json
from pathlib import Path
import re


def digest(path):
    with path.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()


def main():
    checkpoints=[('uniform113570441','primary-','closed block'),('chunk12-runs','progress-','closed runs and residual implication'),
                 ('chunk12','full-','closed chunk'),('conditional14','app-','conditional downstream consumers')]
    groups=[]
    for target,prefix,role in checkpoints:
        f=Path(prefix+'export.log')
        runs={name:json.loads(Path(prefix+name+'.json').read_text()) for name in ('export','conron','leanchecker')}
        msgs={name:Path(prefix+name+'.log').read_text() for name in ('conron','leanchecker')}
        n=re.search(r'accepted (\d+) declarations \(--verified\)',msgs['conron'])
        refusal=re.search(r'declined: non-standard axiom \[at axiom .*?, fold position \d+\]',msgs['conron'])
        assert runs['export']['exit']==runs['leanchecker']['exit']==0
        assert 'Lean default kernel accepts the solution' in msgs['leanchecker']
        assert (runs['conron']['exit']==0 and n) if target!='conditional14' else (runs['conron']['exit']==2 and refusal)
        groups.append(dict(id=target,prefix=prefix,role=role,export_sha256=digest(f),export_bytes=f.stat().st_size,
                           source_export_roots=runs['export']['command'][3:],receipts=runs,
                           verified_declarations=int(n[1]) if n else None,
                           native_refusal=refusal[0] if refusal else None,
                           log_sha256={k:digest(Path(prefix+k+'.log')) for k in msgs}))
    plan=json.loads(Path('chunk-plan.json').read_text())
    ax=json.loads(Path('axiom-delta.json').read_text())
    metrics=dict(pinned_commit='649ccd812871bba1c41e7a9783ac267d4bdce574',launch_checkpoint='238523985671366b83342e61f88fae4888079c0b',
                 target_scan_rows=11475,chunk=12,interval=[2**26,2**27],moduli=2**26,blocks=711,uniform_blocks=155,
                 divisor_blocks=556,closed_chunk_type='LLS.Check.checkChunk 1024 10 (2^26) (2^27) = true',
                 chunk_axioms=['propext','Classical.choice','Quot.sound'],conditional_predicate='Erdos985.DirichletLNonvanishingRightOfHalf',
                 original_native_axioms=15,local_conditional_native_axioms=14,discharged_native_chunk=12,
                 api_requests=0,paid_compute_usd='0.00',uniform_runs=plan['runs'],downstream_delta=ax,exports=groups)
    Path('results.json').write_text(json.dumps(metrics,indent=2)+'\n')
    with Path('run-inventory.csv').open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(['receipt','command','exit','wall_s','cpu_s_including_path_lookup','peak_rss_bytes','log_sha256'])
        for file in sorted(Path('.').glob('*.json')):
            v=json.loads(file.read_text())
            if not isinstance(v,dict) or 'command' not in v:continue
            log=file.with_suffix('.log')
            writer.writerow([file.name,json.dumps(v['command'],ensure_ascii=False),v['exit'],v['wall_seconds'],
                             v['cpu_seconds_including_path_lookup'],v['max_rss_bytes'],digest(log) if log.exists() else ''])


if __name__=='__main__':main()
