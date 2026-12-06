"""Build selected discharged declarations and check one joint proof stream on Linux."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading
import tarfile
import time
from datetime import datetime, timezone

import full_provider as provider
from benchmark_helpers import STAGES
from cloud_replay import restore_paths

WORK = Path.cwd()
RECEIPTS = WORK/'application-receipts'
STD = {'Classical.choice','Quot.sound','propext'}
NATIVE = {f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(15)}
ORIGINAL = {'bach2_unconditional':'Ankeny.BachSubgroupBound 2','miller2_unconditional':'Miller.MillerStatement 2'}
REFINED = {'FM06.ProviderReplay.bach':'Ankeny.BachSubgroupBound 2','FM06.ProviderReplay.miller':'Miller.MillerStatement 2'}
CONRON_SHA = '0e1c67897098eba513f88b16305e24dfd64b35693e7a880f6a2d90c3006cc41b'

def save(label, value):
    record = dict(utc=datetime.now(timezone.utc).isoformat(), **value)
    path = RECEIPTS/(label+'.json')
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    tmp.replace(path)

def accepted_readback(log,targets):
    facts={}
    for name,typename in targets.items():
        if not re.search('^'+re.escape(name)+r'\s*:\s*'+re.escape(typename)+'$',log,re.M):
            raise ValueError('Missing closed type for '+name)
        match=re.search("^'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]+)\]",log,re.M)
        if not match:
            raise ValueError('Missing axiom inventory for '+name)
        got={s.strip() for s in match[1].split(',')}
        expected=STD|NATIVE if name in ORIGINAL else STD
        if got!=expected: raise ValueError(f'Axiom inventory changed for {name}: {sorted(got)}')
        facts[name]={'type':typename,'axioms':sorted(got)}
    return facts

def audit(stream, targets, allowed):
    names={0:''}
    axioms=set()
    roots={}
    h=hashlib.sha256()
    size=0
    with stream.open('rb',buffering=4<<20) as f:
        for line in f:
            h.update(line)
            size+=len(line)
            if line.startswith(b'{"in":'):
                obj=json.loads(line)
                node=obj.get('str') or obj['num']
                base=names[node['pre']]
                piece=node.get('str',str(node.get('i')))
                names[obj['in']]=base+'.'+piece if base else piece
            elif line.startswith((b'{"axiom":',b'{"thm":')):
                kind,entry=next(iter(json.loads(line).items()))
                name=names[entry['name']]
                if kind=='axiom':
                    if entry['isUnsafe']: raise ValueError('Unsafe axiom: '+name)
                    axioms.add(name)
                if name in targets:
                    if kind!='thm' or not all(type(entry[k]) is int for k in ('type','value')) or name in roots:
                        raise ValueError('Expected one proof-bearing declaration: '+name)
                    roots[name]={'type_id':entry['type'],'proof_id':entry['value']}
    if set(roots)!=set(targets) or axioms!=allowed or size!=stream.stat().st_size:
        raise ValueError(f'Audit failed: roots {sorted(roots)}, axioms {sorted(axioms)}, bytes {size}')
    return dict(bytes=size,sha256=h.hexdigest(),roots=roots,axioms=sorted(axioms))

def measured(label, argv, output=None):
    code=provider.measure(label,argv,output)
    facts=dict(STAGES[label])
    for suffix in ('.log','.err'):
        p=WORK/(label+suffix)
        if p.is_file():
            shutil.copyfile(p,RECEIPTS/p.name)
            facts[p.name+'_sha256']=provider.digest(p)
    save(label,facts)
    return code

def preserve(stream, inventory):
    """Prepare a lossless transfer copy while the independent checker runs."""
    partial=WORK/'applications.ndjson.zst.partial'
    archive=WORK/'applications.ndjson.zst'
    try:
        if provider.available() < (12 << 30):
            save('archive-unavailable',dict(reason='less than 12 GiB free before compression'))
            return
        with partial.open('xb') as dest:
            proc=subprocess.Popen(['nice','-n','12','zstd','-q','-7','-T2','-c',str(stream)],stdout=dest)
            while proc.poll() is None:
                if provider.available() < (2 << 30):
                    proc.terminate()
                    proc.wait()
                    raise OSError('Stopped transfer-copy compression with 2 GiB of disk remaining')
                time.sleep(2)
        if proc.returncode: raise RuntimeError('zstd exited '+str(proc.returncode))
        archive_meta=dict(bytes=partial.stat().st_size,sha256=provider.digest(partial),
                          uncompressed_bytes=inventory['bytes'],uncompressed_sha256=inventory['sha256'])
        partial.replace(archive)
        archive.chmod(0o444)
        save('transfer-copy',archive_meta)
    except Exception as e:
        partial.unlink(missing_ok=True)
        save('archive-unavailable',dict(reason=str(e)))

def bootstrap():
    previous=WORK/'attempt-01-run.log'
    if not previous.is_file():
        provider.bootstrap()
        return
    records={}
    for line in previous.read_text().splitlines():
        if line.startswith('FM06_RECORD '): records.update(json.loads(line[len('FM06_RECORD '):]))
    if 'bootstrap' not in records:
        raise ValueError('Previous setup lacks a completed pinned bootstrap')
    for name,digest in records['binaries']['sha256'].items():
        if provider.digest(provider.TOOLS/name)!=digest: raise ValueError('Changed binary '+name)
    for item in provider.PINS['sources'].values():
        if provider.digest(WORK/item['path'])!=item['sha256']: raise ValueError('Changed pinned source')
    for item in provider.PINS['dependencies']:
        root=provider.MATH if item['name']=='mathlib' else provider.MATH/'.lake/packages'/item['name']
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
        if head!=item['rev']: raise ValueError('Changed pinned dependency '+item['name'])
    save('resumed-bootstrap',dict(previous_log_sha256=provider.digest(previous),
                                 binary_sha256=records['binaries']['sha256']))

def unpack_objects(archive, expected):
    """Extract regular, manifest-bound files and reject all archived links."""
    written=set()
    with subprocess.Popen(['zstd','-qdc','--',str(archive)],stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout,mode='r|') as members:
            for member in members:
                prefix='application-olean/'
                rel=member.name.removeprefix(prefix)
                if (not member.name.startswith(prefix) or rel not in expected or rel in written or
                    not member.isreg() or Path(rel).is_absolute() or '..' in Path(rel).parts):
                    raise ValueError('Invalid application object entry '+member.name)
                dest=WORK/'application-olean'/rel
                dest.parent.mkdir(parents=True,exist_ok=True)
                if dest.is_symlink() or not dest.resolve().is_relative_to((WORK/'application-olean').resolve()):
                    raise ValueError('Unsafe extraction path '+rel)
                with dest.open('wb') as out:
                    shutil.copyfileobj(members.extractfile(member),out)
                if member.size!=expected[rel]['bytes'] or provider.digest(dest)!=expected[rel]['sha256']:
                    raise ValueError('Object content mismatch '+rel)
                written.add(rel)
        proc.stdout.read()
        if proc.wait() or written!=set(expected): raise ValueError('Object archive incomplete')

def main():
    RECEIPTS.mkdir(exist_ok=True)
    if not (WORK/'primary-off-guest.json').is_file():
        raise ValueError('Off-guest primary receipt must be saved before follow-up')
    variant=(WORK/'variant').read_text().strip()
    if variant not in ('original','both'): raise ValueError('Unknown variant')
    module='DischargedOriginal' if variant=='original' else 'DischargedApplications'
    targets=ORIGINAL if variant=='original' else {**ORIGINAL,**REFINED}
    save('start',dict(variant=variant,module=module,targets=targets,free=provider.available(),
                      wrapper_sha256=provider.digest(WORK/(module+'.lean'))))
    bootstrap()
    restore_paths()
    verified={}
    for name in (['original','standard'] if variant=='both' else ['original']):
        facts=json.loads((WORK/(name+'-objects.json')).read_text())
        arc=WORK/(name+'-objects.tar.zst')
        if provider.digest(arc)!=facts['archive_sha256']: raise ValueError('Changed objects: '+name)
        expected={rel:item for row in facts['modules'].values() for rel,item in row['parts'].items()}
        unpack_objects(arc,expected)
        for row in facts['modules'].values():
            for rel,item in row['parts'].items():
                path=WORK/'application-olean'/rel
                if rel in verified and verified[rel]!=item: raise ValueError('Conflicting module: '+rel)
                if path.stat().st_size!=item['bytes'] or provider.digest(path)!=item['sha256']:
                    raise ValueError('Object checksum mismatch: '+rel)
                verified[rel]=item
        save('objects-'+name,dict(modules=len(facts['modules']),archive_sha256=facts['archive_sha256']))
    os.environ['LEAN_PATH']=str(WORK/'application-olean')+os.pathsep+os.environ['LEAN_PATH']
    if measured('inputs-readback',['lean','-j1','ApplicationControl.lean']):
        raise ValueError('Application inputs failed the Linux import control')
    provider.restore(provider.read_manifest())
    save('restored',dict(modules=provider.PINS['project_imports'],free=provider.available()))
    if measured('discharged-readback',['lean','-j1','-o',module+'.olean',module+'.lean']):
        raise ValueError('Application elaboration failed')
    facts=accepted_readback((WORK/'discharged-readback.log').read_text(),targets)
    save('types-and-axioms',dict(roots=facts,object_sha256=provider.digest(WORK/(module+'.olean'))))
    out=WORK/'applications.partial'
    stream=WORK/'applications.ndjson'
    if measured('joint-export',['leanexport',module,'--',*targets],out):
        save('partial',dict(bytes=out.stat().st_size))
        raise ValueError('Incomplete application export')
    out.replace(stream)
    stream.chmod(0o444)
    inventory=audit(stream,targets,set().union(*(item['axioms'] for item in facts.values())))
    save('stream-audit',inventory)
    archiver=threading.Thread(target=preserve,args=(stream,inventory),daemon=False)
    archiver.start()
    check_export(stream,inventory)

def check_export(stream,inventory):
    binary=WORK/'con-ron-source'
    if provider.digest(binary)!=CONRON_SHA: raise ValueError('con-ron digest mismatch')
    binary.chmod(0o700)
    cp=measured('conron',[str(binary),'--verified','--jobs=4','--progress=5000',str(stream)])
    found=re.findall(r'^.*accepted (\d+) declarations \(--verified\).*$',(WORK/'conron.log').read_text(),re.M)
    after=provider.digest(stream)
    save('conron-verdict',dict(exit=cp,accepted=cp==0 and len(found)==1 and after==inventory['sha256'],
                  declarations=int(found[0]) if len(found)==1 else None,postcheck_sha256=after))
    os.environ['MIMALLOC_GENERIC_COLLECT']='1000000'
    code=measured('applications-stock',['leanchecker','--from-export',str(stream)])
    log=(WORK/'applications-stock.log').read_text().splitlines()
    after=provider.digest(stream)
    save('lean-verdict',dict(exit=code,accepted=code==0 and log.count('Lean default kernel accepts the solution')==1 and after==inventory['sha256'],
                          postcheck_sha256=after))

if __name__=='__main__':
    try:
        import sys
        if sys.argv[1:]==['--resume-checkers']:
            inventory=json.loads((RECEIPTS/'stream-audit.json').read_text())
            stream=WORK/'applications.ndjson'
            if (RECEIPTS/'conron-verdict.json').exists() or (RECEIPTS/'lean-verdict.json').exists():
                raise ValueError('A checker already has a terminal disposition')
            if (stream.stat().st_size!=inventory['bytes'] or stream.stat().st_mode & 0o222
                or provider.digest(stream)!=inventory['sha256']):
                raise ValueError('Completed joint export no longer matches its audit')
            os.environ['PATH']=str(provider.TOOLS)+os.pathsep+os.environ['PATH']
            os.environ['LEAN_NUM_THREADS']='1'
            check_export(stream,inventory)
        elif not sys.argv[1:]:
            main()
        else:
            raise ValueError('Unknown invocation')
    except Exception as error:
        RECEIPTS.mkdir(exist_ok=True)
        save('error',dict(kind=type(error).__name__,diagnostic=str(error)[-900:]))
        raise
