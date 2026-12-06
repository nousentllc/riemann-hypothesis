"""Elaborate the closed controls, then require two affirmative export verdicts."""
import json
import re
import subprocess
import time
from challenge_env import AXIOMS, BIN, ENV, HERE, digest

MODULE='MutationInstances'
NAMES=['top_counterexample','bach_half_counterexample','miller_quarter_counterexample',
       'bach_halved_original','bach_three_positive','example2047','example5455590801']
ROOTS=['FM06.Instances.'+name for name in NAMES]

def check():
    stream=HERE/(MODULE+'.ndjson')
    stages={}
    expected=None
    for label,cmd in [
        ('elaborate',[BIN/'lean','-j1','-o',MODULE+'.olean',MODULE+'.lean']),
        ('export',[BIN/'leanexport',MODULE,'--',*ROOTS]),
        ('stock',[BIN/'leanchecker','--from-export',stream.name]),
        ('conron',[BIN/'con-ron','--verified',stream.name])
    ]:
        out=stream if label=='export' else HERE/('instances-'+label+'.stdout')
        err=HERE/('instances-'+label+'.stderr')
        start=time.monotonic()
        with out.open('wb') as so,err.open('wb') as se:
            rc=subprocess.call(cmd,cwd=HERE,env=ENV,stdout=so,stderr=se)
        stages[label]=dict(command=[cmd[0].name,*cmd[1:]],exit=rc,wall_seconds=time.monotonic()-start,
                           stdout_sha256=digest(out),stderr_sha256=digest(err))
        if rc:raise RuntimeError(f'{label} exited {rc}: {out.name} {err.name}')
        if label=='export':expected=digest(stream)
        if label in ('stock','conron') and digest(stream)!=expected:raise ValueError('Changed proof input')
    stock=(HERE/'instances-stock.stdout').read_text().splitlines()
    con=(HERE/'instances-conron.stdout').read_text().splitlines()
    counts=[m[1] for line in con if (m:=re.fullmatch(r'con-ron: accepted (\d+) declarations \(--verified\)',line))]
    if stock.count('Lean default kernel accepts the solution')!=1 or len(counts)!=1:raise ValueError('Missing verdict')
    audit=(HERE/'instances-elaborate.stdout').read_text()
    closure={}
    for root in ROOTS:
        found=re.search("^'"+re.escape(root)+r"' depends on axioms: \[([^\]]*)\]$",audit,re.M)
        if found:axes=found[1].split(', ') if found[1] else []
        elif "'"+root+"' does not depend on any axioms" in audit:axes=[]
        else:raise ValueError(root)
        if not set(axes)<=set(AXIOMS):raise ValueError((root,axes))
        closure[root]=axes
    out=dict(roots=closure,declarations=int(counts[0]),bytes=stream.stat().st_size,sha256=expected,
             source_sha256=digest(HERE/(MODULE+'.lean')),stages=stages)
    (HERE/'mutation-results.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':check()
