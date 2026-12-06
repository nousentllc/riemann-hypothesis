"""Compare the archived and arithmetic records at the sole unresolved directly used constant."""
import argparse
from array import array
from functools import lru_cache
import hashlib
import json
import mmap
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from link_export import table_name, transform_expr

NAME="Std.instLawfulBEqOrdOfLawfulOrderOrdOfLawfulOrderBEq"
def examine(f,ident):
    marker=b'{"thm":{"all":['+str(ident).encode()+b']'
    offsets=array("I")
    names=[None];levels={0:"zero"}
    def spelling(i):
        words=[]
        while i:
            i,kind,v=names[i];words.append(str(v))
        return ".".join(reversed(words))
    with mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        while raw:=mm.readline():
            if raw.startswith(marker):
                row=json.loads(raw)['thm'];break
            if raw.startswith(b'{"in":'):
                r=json.loads(raw)
                if r['in']!=len(names):raise ValueError('Name order')
                names.append(table_name(r))
            elif raw.startswith(b'{"il":'):
                r=json.loads(raw);i=r.pop('il');k,v=next(iter(r.items()))
                levels[i]={k:spelling(v) if k=='param' else ([levels[x] for x in v] if isinstance(v,list) else levels[v])}
            elif raw.startswith((b'{"ie":',b'{"const":',b'{"app":',b'{"bvar":',b'{"forallE":')):
                offsets.append(mm.tell()-len(raw))
        else:raise ValueError('Declaration missing')
        if spelling(row['name'])!=NAME:raise ValueError('Wrong declaration')
        @lru_cache(maxsize=None)
        def expr(x):
            mm.seek(offsets[x]);r=json.loads(mm.readline())
            if r['ie']!=x:raise ValueError('Expression order')
            v=transform_expr(r,spelling,expr,levels.__getitem__)
            k,node=next(iter(v.items()))
            if k in ('lam','forallE','letE'):node.pop('name')
            return v
        return row, {k:expr(row[k]) for k in ('type','value')}

def diff(left,right,path=""):
    if type(left)!=type(right):
        yield (path,"different node types");return
    if isinstance(left,dict):
        if left.keys()!=right.keys():
            yield (path,["node keys",sorted(left),sorted(right)]);return
        for k in left:yield from diff(left[k],right[k],path+"/"+k)
    elif isinstance(left,list):
        if len(left)!=len(right):yield (path,["list lengths",len(left),len(right)])
        for i,(x,y) in enumerate(zip(left,right)):yield from diff(x,y,path+"/"+str(i))
    elif left!=right:yield(path,[left,right])

def main(o):
    base_id=460307;ref_id=263983;marker=b'{"thm":{"all":[460307]'
    o.work.mkdir(exist_ok=True,parents=True)
    with o.reference.open('rb') as f:ref,r=examine(f,ref_id)
    with tempfile.TemporaryFile(dir=o.work) as scratch:
        cmd=[sys.executable,"-Bu",str(Path(__file__).with_name("recover_and_link.py")),"--emit","--archive",str(o.archive),"--recovery",str(o.recovery),
             "--work",str(o.work),"--suffix",str(o.suffix),"--receipt",str(o.work/"unused.json")]
        byte_hash=hashlib.sha256();seen=False
        with subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,start_new_session=True) as proc:
            try:
                spill=b""
                while chunk:=proc.stdout.read(4<<20):
                    buf=spill+chunk;end=buf.rfind(b'\n')+1;spill=buf[end:];buf=buf[:end]
                    pos=buf.find(marker)
                    if pos>=0:buf=buf[:buf.index(b'\n',pos)+1];seen=True
                    byte_hash.update(buf);scratch.write(buf)
                    if seen:break
            finally:os.killpg(proc.pid,signal.SIGTERM);proc.stdout.close();proc.wait()
        if not seen:raise ValueError("Expected archived theorem missing")
        size=scratch.tell();scratch.flush()
        base,b=examine(scratch,base_id)
    out=dict(name=NAME,reference_record=ref,base_record=base,base_prefix_bytes=size,base_prefix_sha256=byte_hash.hexdigest(),scope="Every type and value expression expanded with de Bruijn indices and exact global names; only local binder labels removed.")
    for part in ("type","value"):
        dif=list(diff(r[part],b[part]))
        out[part]={"identical":not dif,"difference_count":len(dif),"first_differences":dif[:16]}
    o.output.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('reference','archive','recovery','suffix','work','output'):p.add_argument('--'+n,required=True,type=Path)
    main(p.parse_args())
