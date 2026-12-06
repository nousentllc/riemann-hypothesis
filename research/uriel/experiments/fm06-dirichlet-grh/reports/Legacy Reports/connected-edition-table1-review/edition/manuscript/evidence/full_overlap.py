"""Audit all shared declarations, erasing only local binder labels and lam/forall binderInfo."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def run(a):
    w=a.work.resolve()
    w.mkdir(parents=True,exist_ok=True)
    cmp=a.comparator.resolve()
    def compare(s,t):
        with t.open('rb') as f:return json.loads(subprocess.check_output([cmp,s,'--erase-binder-annotations'],stdin=f))
    good=a.controls/'joined.ndjson'
    altered=w/'annotations-control.ndjson'
    data=good.read_bytes()
    if b'"binderInfo":"default"' not in data:raise ValueError('Missing control field')
    altered.write_bytes(data.replace(b'"binderInfo":"default"',b'"binderInfo":"implicit"'))
    positive=compare(good,altered)
    negative=compare(good,a.controls/'mutant.ndjson')
    assert positive['common_groups'] and positive['different_groups']==0 and negative['different_groups']>0
    raw=a.reference.resolve()
    if sha(raw)!='cde003c86ed230781afe65e087043c6f7b1c1e24b0b9b604f42a8713bc588b43':raise ValueError('Reference identity')
    empty=w/'empty.suffix'
    empty.write_bytes(b'')
    rec=w/'recovered.json'
    cmd=[sys.executable,'-B',a.recovery/'recover_and_link.py','--emit','--archive',a.archive.resolve(),'--recovery',a.recovery.resolve(),'--work',w,'--suffix',empty,'--receipt',rec]
    start=time.monotonic()
    with (w/'recovery.log').open('wb') as err,subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=err) as dec:
        p=subprocess.run([cmp,raw,'--erase-binder-annotations'],stdin=dec.stdout,capture_output=True)
        dec.stdout.close()
        if p.returncode or dec.wait():raise RuntimeError((p.returncode,p.stderr,dec.returncode))
    full=json.loads(p.stdout)
    saved=json.loads(rec.read_text())
    assert full['input_bytes']==saved['bytes']==62113469673 and saved['sha256']=='622184b4e2dd53b619a7d1ad1e0e6f50b833fafac08a4586c22254d2599d5717'
    assert full['common_declarations']==44684 and full['common_groups']==42764
    result={"mode":"Ignore local binder names and lambda/forall binderInfo. Keep constants, proof bodies, bound variable indices, universe data and let nondep.",'positive':positive,'ill_typed_control':negative,'full':full,'input_sha256':saved['sha256'],'reference_sha256':sha(raw),'reader_sha256':sha(cmp),'seconds':time.monotonic()-start}
    (w/'annotated-overlap.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(full))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('work','comparator','reference','archive','recovery','controls'):p.add_argument('--'+k,type=Path,required=True)
    run(p.parse_args())
