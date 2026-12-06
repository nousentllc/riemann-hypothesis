"""Attempt a full Main-root replay using the exact public provider cache."""
import collections
import gzip
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import tempfile
import threading
import time

from benchmark_helpers import WORK, available, checkout_at, digest, download, measure, report, run

PINS=json.loads(Path('inputs.json').read_text())
TOOLS=WORK/'lean-4.36.0-linux/bin'
MATH=WORK/'mathlib'
OVERLAY=WORK/'provider-olean'
PARTS=('.olean','.olean.private','.olean.server','.ir','.ir.sig')
BATCH_SIZE=480
DOWNLOAD_PARALLELISM=8
MAP_LIMIT=Path('/proc/sys/vm/max_map_count')
MAP_RETEST=1048576

def cgroup_files():
    entries=Path('/proc/self/cgroup').read_text().splitlines()
    relative=next((line[3:] for line in entries if line.startswith('0::')),None)
    if relative is None:
        return {}
    base=Path('/sys/fs/cgroup')/relative.lstrip('/')
    paths={k:base/k for k in ('memory.current','memory.max','memory.peak','memory.events','memory.swap.max')}
    return {k:v for k,v in paths.items() if v.is_file()}

def cgroup_snapshot():
    return {name:p.read_text().strip() for name,p in cgroup_files().items()}

def bootstrap():
    disk=shutil.disk_usage(WORK)
    host=dict(architecture=platform.machine(),kernel=platform.release(),image=os.environ.get('ImageVersion'),
              runner=os.environ.get('RUNNER_ENVIRONMENT'),cpu_count=len(os.sched_getaffinity(0)),
              memtotal=Path('/proc/meminfo').read_text().splitlines()[0],nofile=resource.getrlimit(resource.RLIMIT_NOFILE),
              kernel_file_max=Path('/proc/sys/fs/file-max').read_text().strip(),fs_total=disk.total,fs_free=disk.free,
              cgroup=cgroup_snapshot(),vm_max_map_count=int(MAP_LIMIT.read_text()))
    report('host',host)
    assert platform.system()=='Linux' and host['architecture']=='x86_64'
    assert host['runner']!='github-hosted'
    asset=WORK/'lean.tar.zst'
    download('https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst',asset,PINS['linux_release_sha256'])
    run('tar','--zstd','-xf',asset)
    asset.unlink()
    os.environ.update(PATH=str(TOOLS)+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='1')
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert '4.36.0' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version
    report('binaries',dict(version=version,sha256={n:digest(TOOLS/n) for n in ('lean','leanexport','leanchecker','con-ron','leantar')}))
    checkout_at('https://github.com/leanprover-community/mathlib4',PINS['mathlib'],MATH)
    pinned={p['name']:p for p in PINS['dependencies']}
    deps=json.loads((MATH/'lake-manifest.json').read_text())['packages']
    for item in deps:
        pin=pinned[item['name']]
        assert item['rev']==pin['rev'] and item['url']==pin['url']
        checkout_at(item['url'],item['rev'],MATH/'.lake/packages'/item['name'])
    run('lake','exe','cache','get','Mathlib',cwd=MATH)
    libpaths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=MATH,text=True).strip()
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[OVERLAY,WORK,*[(MATH/p).resolve() for p in libpaths.split(os.pathsep) if p]]))
    for source in PINS['sources'].values():
        path=source['path']
        url='https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/'+PINS['provider']+'/'+path
        download(url,WORK/path,source['sha256'])
    report('bootstrap',dict(disk_free=available(),source_sha256={n:digest(WORK/p['path']) for n,p in PINS['sources'].items()}))

def read_manifest():
    path=WORK/'modules.jsonl.gz'
    download(PINS['cache_manifest_url'],path,PINS['cache_manifest_sha256'])
    with gzip.open(path,'rt') as handle:
        identity=json.loads(next(handle))
        assert identity==PINS['cache_header']
        rows=[tuple(json.loads(line)) for line in handle]
    assert len(rows)==len({row[0] for row in rows})==PINS['project_imports']==identity['modules']
    for name,key,filename,checksum in rows:
        assert all(part and '/' not in part and '\\' not in part for part in name.split('.'))
        assert re.fullmatch('[0-9a-f]{16}',key) and re.fullmatch('[0-9a-f]{16}\\.ltar',filename)
        assert re.fullmatch('[0-9a-f]{64}',checksum)
    assert 'Main' in {row[0] for row in rows}
    report('manifest',dict(rows=len(rows),sha256=digest(path),header=identity))
    return rows

def fetch_batch(rows,directory):
    config=directory/'curl.conf'
    pending={row[2]:row[3] for row in rows}
    for bulk_attempt in range(1,4):
        config.write_text(''.join(f'url = "{PINS["artifact_origin"]+name[:-5]}.art"\noutput = "{directory/name}"\n' for name in pending))
        result=subprocess.run(['curl','--proto','=https','--proto-redir','=https','--fail','--silent','--show-error',
                               '--location','--parallel','--parallel-max',str(DOWNLOAD_PARALLELISM),
                               '--connect-timeout','12','--max-time','90','--speed-time','25','--speed-limit','512',
                               '--retry','4','--retry-all-errors','--retry-max-time','160','--config',str(config)],
                              text=True,stderr=subprocess.PIPE)
        pending={name:checksum for name,checksum in pending.items()
                 if not (directory/name).is_file() or digest(directory/name)!=checksum}
        if not pending:
            return bulk_attempt
        for name in pending:
            (directory/name).unlink(missing_ok=True)
        report('transfer_retry',dict(remaining=len(pending),attempt=bulk_attempt,exit=result.returncode,
                                     diagnostic=result.stderr[-600:]))
    raise RuntimeError(f'Incomplete or invalid pinned transfers: {list(pending)[:10]} ({len(pending)} total)')

def restore(rows):
    start=time.monotonic()
    totals=collections.Counter()
    batch_count=0
    try:
        for at in range(0,len(rows),BATCH_SIZE):
            selected=rows[at:at+BATCH_SIZE]
            with tempfile.TemporaryDirectory(dir=WORK,prefix='cache-batch-') as tmp:
                batch=Path(tmp)
                totals['transfer_rounds']+=fetch_batch(selected,batch)
                jobs=[]
                for i,(_,key,name,_) in enumerate(selected):
                    scratch=batch/str(i)
                    (scratch/'lib').mkdir(parents=True)
                    (scratch/'ir').mkdir()
                    jobs.append(dict(file=str(batch/name),hash=key,
                                     base=[str(scratch/'lib'),str(scratch/'ir')]))
                run('leantar','--jobs','4','-f','-x','-j','-',input=json.dumps(jobs),text=True)
                for i,(name,_,filename,_) in enumerate(selected):
                    parts=name.split('.')
                    prefix=parts[-1]
                    source=batch/str(i)/'lib'
                    assert (source/(prefix+'.olean')).is_file()
                    target=OVERLAY.joinpath(*parts[:-1])
                    target.mkdir(parents=True,exist_ok=True)
                    totals['archive_bytes']+=(batch/filename).stat().st_size
                    for suffix in PARTS:
                        part=source/(prefix+suffix)
                        if part.is_file():
                            stat=part.stat()
                            totals['object_logical_bytes']+=stat.st_size
                            totals['object_allocated_bytes']+=stat.st_blocks*512
                            totals['object_files']+=1
                            part.rename(target/part.name)
                    totals['modules']+=1
            batch_count+=1
            if batch_count % 10==0 or totals['modules']==len(rows):
                report('restore_progress',dict(totals,wall_seconds=round(time.monotonic()-start,3),free_bytes=available()))
    finally:
        report('restore_total',dict(totals,wall_seconds=round(time.monotonic()-start,3),free_bytes=available()))
    assert totals['modules']==PINS['project_imports']

def audit(stream, target, axioms):
    names={0:''}
    roots={}
    seen=set()
    with stream.open('rb') as handle:
        for line in handle:
            if line.startswith(b'{"in":'):
                obj=json.loads(line)
                val=obj.get('str') or obj['num']
                part=val.get('str',str(val.get('i')))
                prefix=names[val['pre']]
                names[obj['in']]=prefix+'.'+part if prefix else part
            elif line.startswith((b'{"thm":',b'{"axiom":')):
                kind,obj=next(iter(json.loads(line).items()))
                name=names[obj['name']]
                if kind=='axiom':
                    assert not obj['isUnsafe']
                    seen.add(name)
                if name==target:
                    assert kind=='thm' and name not in roots and isinstance(obj['value'],int)
                    roots[name]=dict(kind=kind,type_id=obj['type'],value_id=obj['value'])
    assert set(roots)=={target} and sorted(seen)==axioms
    return dict(bytes=stream.stat().st_size,sha256=digest(stream),roots=roots,axiom_declarations=sorted(seen))

def readback_full():
    target=PINS['target']
    module=PINS['module']
    (WORK/'ProviderReadback.lean').write_text(f'import {module}\n#check {target}\n#print axioms {target}\n')
    argv=['lean','-j1','ProviderReadback.lean']
    before=int(MAP_LIMIT.read_text())
    if measure('readback-default',argv)==0:
        report('map_limit',dict(initial=before,used=before,changed=False))
        return (WORK/'readback-default.log').read_text()
    error=(WORK/'readback-default.log').read_text()
    if before>=MAP_RETEST or 'failed to read file' not in error:
        raise RuntimeError('Readback failed outside the matched map-count criterion')
    run('sudo','sysctl','-w',f'vm.max_map_count={MAP_RETEST}')
    after=int(MAP_LIMIT.read_text())
    assert after==MAP_RETEST
    report('map_limit',dict(initial=before,used=after,changed=True))
    if measure('readback',argv):
        raise RuntimeError('Exact Main import or theorem readback failed after increasing the map limit')
    return (WORK/'readback.log').read_text()

def replay():
    target=PINS['target']
    module=PINS['module']
    text=readback_full()
    assert re.search(r'^'+re.escape(target)+r'\s*:\s*'+re.escape(PINS["type_name"])+r'\s*$',text,re.M)
    match=re.search(r"^'"+re.escape(target)+r"' depends on axioms:\s*\[([^\]]*)\]",text,re.M)
    if match:
        axioms=sorted(part.strip() for part in match[1].split(',') if part.strip())
    else:
        assert f"'{target}' does not depend on any axioms" in text
        axioms=[]
    report('provider_readback',dict(text=text,axioms=axioms))
    stream=WORK/'provider.ndjson'
    status=measure('export',['leanexport',module,'--',target],stream)
    if status:
        report('partial_export',dict(bytes=stream.stat().st_size,exit=status))
        raise RuntimeError('The single-root proof stream did not finish')
    facts=audit(stream,target,axioms)
    report('stream',facts)
    stream.chmod(0o444)
    stock=measure('leanchecker',['leanchecker','--from-export',stream.name])
    independent=measure('conron',['con-ron','--verified','--jobs=2',stream.name])
    lean_ok=stock==0 and 'Lean default kernel accepts the solution' in (WORK/'leanchecker.log').read_text()
    verdict=re.search(r'^con-ron: accepted (\d+) declarations \(--verified\)$',(WORK/'conron.log').read_text(),re.M)
    con_ok=independent==0 and bool(verdict)
    assert digest(stream)==facts['sha256']
    report('acceptance',dict(leanchecker=lean_ok,conron_verified=con_ok,declarations=int(verdict[1]) if con_ok else None))
    if not (lean_ok and con_ok):
        raise SystemExit(2)

def main(workflow=None):
    stop=threading.Event()
    start=time.monotonic()
    free=available()
    low=free
    mem_low=None
    cgroup_start=cgroup_snapshot()
    def sample():
        nonlocal low,mem_low
        low=min(low,available())
        current=next(int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines() if line.startswith('MemAvailable:'))
        mem_low=current if mem_low is None else min(mem_low,current)
    def monitor():
        while not stop.wait(.5):
            sample()
    monitor_thread=threading.Thread(target=monitor,daemon=True)
    monitor_thread.start()
    try:
        if workflow is None:
            bootstrap()
            restore(read_manifest())
            replay()
        else:
            workflow()
    finally:
        stop.set()
        monitor_thread.join()
        sample()
        report('job_measurement',dict(wall_seconds=round(time.monotonic()-start,3),initial_free=free,
               minimum_free=low,final_free=available(),minimum_host_mem_available_bytes=mem_low,
               disk_sample_seconds=.5,process_fd_sample_seconds=.25,cgroup_start=cgroup_start,cgroup_end=cgroup_snapshot()))

if __name__=='__main__':
    main()

