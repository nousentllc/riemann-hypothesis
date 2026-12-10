"""Build the shorter provider's Main closure without modifying the FM-06 cache."""
import argparse, concurrent.futures, hashlib, json, os, re, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--source',type=Path,required=True)
p.add_argument('--work',type=Path,required=True)
p.add_argument('--lean',type=Path,required=True)
p.add_argument('--dependencies',type=Path,required=True)
p.add_argument('--jobs',type=int,default=3)
p.add_argument('--watch-repairs',action='store_true')
p.add_argument('--job-limit-file',type=Path)
p.add_argument('--root',default='Main')
p.add_argument('--prioritize',action='append',default=[])
a=p.parse_args()
src=a.source.resolve()
w=a.work.resolve()
lib=w/'lib'
logs=w/'logs'
lib.mkdir(parents=True,exist_ok=True);logs.mkdir(exist_ok=True)
dep=a.dependencies.resolve().read_text().strip()
lean=str(a.lean.resolve())
env={**os.environ,'PATH':os.pathsep.join([str(Path(lean).parent),os.environ.get('PATH','')]),
     'LEAN_PATH':os.pathsep.join([str(lib),dep]),'LEAN_NUM_THREADS':'1'}
options=['-j1','--tstack=400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-DmaxHeartbeats=4000000']
graph={}
def path(m,root,suffix):
    return root.joinpath(*m.split('.')).with_suffix(suffix)
def project_imports(text):
    imports=set(re.findall(r'^(?:public |private |meta )?import ([A-Za-z0-9_.]+)\s*$',text,re.M))
    return {n for n in imports if path(n,src,'.lean').is_file()}
def visit(m):
    if m in graph:return
    own=project_imports(path(m,src,'.lean').read_text())
    graph[m]=own
    for n in sorted(own):visit(n)
visit(a.root)
priority=set(a.prioritize)
assert priority<=graph.keys(),sorted(priority-graph.keys())
todo=list(priority)
while todo:
    for dep in graph[todo.pop()]-priority:
        priority.add(dep)
        todo.append(dep)
(w/'graph.json').write_text(json.dumps({m:sorted(ns) for m,ns in sorted(graph.items())},indent=2)+'\n')
print(f'{len(graph)} source modules in closure of {a.root}',flush=True)
def build(m):
    out=path(m,lib,'.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    cmd=[lean,*options,'-o',str(out),str(path(m,src,'.lean').relative_to(src))]
    digest=hashlib.sha256(path(m,src,'.lean').read_bytes()).hexdigest()
    start=time.monotonic()
    with (logs/(m+'.log')).open('w') as f:
        r=subprocess.run(cmd,cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
    return {'module':m,'source_sha256':digest,'command':cmd,'exit':r.returncode,'seconds':time.monotonic()-start}
seed=w/'seed.json'
ok=set()
if seed.exists():
    for record in json.loads(seed.read_text())['seeded']:
        module=record['module']
        assert module in graph,module
        output=path(module,lib,'.olean')
        assert hashlib.sha256(output.read_bytes()).hexdigest()==record['sha256'],module
        ok.add(module)
    assert all(graph[module]<=ok for module in ok)
pending=set(graph)-ok
failed={}
active={}
print(f'{len(ok)} completed modules recovered from the seed',flush=True)
with (w/'build.jsonl').open('w') as record, concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
    while pending or active or (a.watch_repairs and failed):
        if a.watch_repairs:
            for m,digest in list(failed.items()):
                source=path(m,src,'.lean').read_text()
                if hashlib.sha256(source.encode()).hexdigest()==digest:continue
                if project_imports(source)!=graph[m]:continue
                old_log=logs/(m+'.log')
                old_log.rename(logs/(m+'.'+digest[:12]+'.log'))
                pending.add(m)
                failed.pop(m)
                print(f'Retrying edited source {m}',flush=True)
        limit=a.jobs
        if a.job_limit_file and a.job_limit_file.exists():
            limit=max(1,min(limit,int(a.job_limit_file.read_text().strip())))
        for m in sorted(pending,key=lambda name:(name not in priority,name)):
            if len(active)>=limit:break
            if graph[m]<=ok:
                pending.remove(m)
                active[pool.submit(build,m)]=m
        if not active:
            if a.watch_repairs and failed:
                time.sleep(3)
                continue
            break
        done,_=concurrent.futures.wait(active,timeout=8 if a.watch_repairs else None,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in done:
            m=active.pop(f);r=f.result()
            if r['exit']==0:ok.add(m)
            else:failed[m]=r['source_sha256']
            record.write(json.dumps(r)+'\n');record.flush()
            print(f"{len(ok)}/{len(graph)} {m} exit={r['exit']} {r['seconds']:.1f}s",flush=True)
result={'accepted':sorted(ok),'failed':sorted(failed),'pending':sorted(pending),'root':a.root,'dependency_paths':dep.split(os.pathsep)}
(w/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
raise SystemExit(0 if a.root in ok else 1)
