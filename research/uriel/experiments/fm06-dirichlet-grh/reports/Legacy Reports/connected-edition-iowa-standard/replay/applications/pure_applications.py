"""Export only the two FM-06 consequence roots and independently audit and replay that stream."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

import full_provider as provider
import checked_resume as joint
from cloud_replay import restore_paths

WORK=Path.cwd()
REC=WORK/'pure-receipts'
ARCHIVE=WORK/'three-axiom.ndjson.zst'
STREAM=WORK/'three-axiom.ndjson'
TARGETS={'FM06.ProviderReplay.bach','FM06.ProviderReplay.miller'}
def save(label,values):
    target=REC/(label+'.json')
    temp=target.with_suffix('.tmp')
    temp.write_text(json.dumps(dict(utc=datetime.now(timezone.utc).isoformat(),**values),sort_keys=True,indent=2)+'\n')
    temp.replace(target)
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def export():
    old=json.loads((joint.RECEIPTS/'types-and-axioms.json').read_text())
    if digest(WORK/'DischargedApplications.olean')!=old['object_sha256']:raise ValueError('Original application module changed')
    for name in TARGETS:
        if set(old['roots'][name]['axioms'])!=joint.STD:raise ValueError('Inputs differ')
    restore_paths()
    os.environ['LEAN_PATH']=str(WORK/'application-olean')+os.pathsep+os.environ['LEAN_PATH']
    cmd=['leanexport','DischargedApplications','--','FM06.ProviderReplay.bach','FM06.ProviderReplay.miller']
    temp=ARCHIVE.with_suffix('.partial')
    save('started',dict(argv=cmd,object_sha256=old['object_sha256'],free_bytes=provider.available()))
    start=time.monotonic()
    with temp.open('xb') as dest, (REC/'export.err').open('wb') as err, (REC/'compress.err').open('wb') as cerr:
        with subprocess.Popen(['zstd','-q','-7','-T2','-c'],stdin=subprocess.PIPE,stdout=dest,stderr=cerr) as compressor:
            proc=subprocess.Popen(cmd,stdout=compressor.stdin,stderr=err)
            compressor.stdin.close()
            while True:
                if provider.available()<2*(2**30): proc.terminate()
                pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
                if pid:
                    proc.returncode=os.waitstatus_to_exitcode(status)
                    break
                time.sleep(.5)
            cz=compressor.wait()
        if proc.returncode or cz: raise RuntimeError(f'Export exit {proc.returncode}, compression exit {cz}')
    temp.replace(ARCHIVE)
    ARCHIVE.chmod(0o444)
    save('exported',dict(bytes=ARCHIVE.stat().st_size,archive_sha256=digest(ARCHIVE),wall_seconds=time.monotonic()-start,
         peak_exporter_rss_bytes=usage.ru_maxrss*1024,user_seconds=usage.ru_utime,system_seconds=usage.ru_stime))
def inspect_compressed():
    names={0:''}; roots={}; axioms=set(); size=0; h=hashlib.sha256()
    with subprocess.Popen(['zstd','-qdc','--',str(ARCHIVE)],stdout=subprocess.PIPE,bufsize=4<<20) as dec:
        for line in dec.stdout:
            h.update(line);size+=len(line)
            if line.startswith(b'{"in":'):
                obj=json.loads(line);node=obj.get('str') or obj['num']
                parent=names[node['pre']]; part=node.get('str',str(node.get('i')))
                names[obj['in']]=parent+'.'+part if parent else part
            elif line.startswith((b'{"axiom":',b'{"thm":')):
                kind,v=next(iter(json.loads(line).items())); n=names[v['name']]
                if kind=='axiom':
                    if v.get('isUnsafe'):raise ValueError('Unsafe axiom')
                    axioms.add(n)
                if n in TARGETS:
                    if n in roots or kind!='thm' or not all(type(v[k]) is int for k in ('type','value')):raise ValueError('Root proof missing')
                    roots[n]={'type_id':v['type'],'proof_id':v['value']}
        if dec.wait():raise ValueError('Archive failed to decode')
    if set(roots)!=TARGETS or axioms!=joint.STD:raise ValueError(f'Unexpected roots or axiom closure: {roots}, {axioms}')
    result=dict(bytes=size,sha256=h.hexdigest(),roots=roots,axioms=sorted(axioms))
    save('audit',result)
    return result
def materialize(audit):
    free=provider.available()
    if free<audit['bytes']+3*(2**30):
        overlay=WORK/'provider-olean'
        original=json.loads((joint.RECEIPTS/'restored.json').read_text())
        if (not (overlay/'Main.olean').is_file() or overlay.is_symlink() or overlay.parent.resolve()!=WORK
            or original['modules']!=149395 or not (REC/'audit.json').is_file() or not (joint.RECEIPTS/'stream-audit.json').is_file()):
            raise ValueError('Cached module directory did not meet regeneration criteria')
        shutil.rmtree(overlay)
        save('released-cache',dict(modules=original['modules'],free_before=free,free_after=provider.available(),
            manifest_sha256=provider.PINS['cache_manifest_sha256']))
    if provider.available()<audit['bytes']+2*(2**30):raise ValueError('Insufficient disk for verified expansion')
    tmp=STREAM.with_suffix('.partial')
    with tmp.open('xb') as dest:subprocess.run(['zstd','-qdc','--',str(ARCHIVE)],stdout=dest,check=True)
    if tmp.stat().st_size!=audit['bytes'] or digest(tmp)!=audit['sha256']:raise ValueError('Pure stream identity mismatch')
    tmp.replace(STREAM);STREAM.chmod(0o444)
    save('materialized',dict(bytes=audit['bytes'],sha256=audit['sha256'],free_bytes=provider.available()))
def checks(audit):
    import re
    binary=WORK/'con-ron-source'
    if digest(binary)!=joint.CONRON_SHA:raise ValueError('Unexpected con-ron')
    os.environ['PATH']=str(provider.TOOLS)+os.pathsep+os.environ['PATH']
    os.environ.update(LEAN_NUM_THREADS='1',MIMALLOC_GENERIC_COLLECT='1000000')
    probes=[('pure-conron',[str(binary),'--verified','--jobs=4','--progress=5000',str(STREAM)]),
            ('pure-stock',['leanchecker','--from-export',str(STREAM)])]
    for name,cmd in probes:
        before=datetime.now(timezone.utc).isoformat()
        save(name+'-started',dict(argv=[Path(c).name if '/' in c else c for c in cmd],input_sha256=audit['sha256']))
        code=provider.measure(name,cmd)
        facts=dict(joint.STAGES[name])
        for suffix in ('.log','.err'):
            src=WORK/(name+suffix);shutil.copyfile(src,REC/src.name)
            facts[src.name+'_sha256']=digest(src)
        log=(WORK/(name+'.log')).read_text()
        lines=re.findall(r'^con-ron: accepted (\d+) declarations \(--verified\)$',log,re.M)
        positive=len(lines)==1 if name=='pure-conron' else log.splitlines().count('Lean default kernel accepts the solution')==1
        post=digest(STREAM)
        save(name+'-verdict',dict(exit=code,accepted=code==0 and positive and post==audit['sha256'],
            declarations=int(lines[0]) if lines else None,postcheck_sha256=post,measurement=facts,start_utc=before))
def main():
    REC.mkdir(exist_ok=False)
    try:
        export()
        audit=inspect_compressed()
        materialize(audit)
        checks(audit)
    except Exception as e:
        save('error',dict(error=type(e).__name__,diagnostic=str(e)[-700:]))
        raise
if __name__=='__main__':main()
