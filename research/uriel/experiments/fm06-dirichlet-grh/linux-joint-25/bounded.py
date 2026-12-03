"""Replay the frozen 25 provider roots on a fresh standard Linux runner."""
import concurrent.futures
import difflib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import quote

WORK = Path.cwd()
PINS = json.loads((Path(__file__).parent / 'inputs.json').read_text())
TOOLS = WORK / 'lean-4.36.0-linux/bin'
MATH = WORK / 'mathlib'
OVERLAY = WORK / 'overlay'
SAMPLES = {}
STAGES = {}


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def report(key, value):
    print('FM06_RECORD ' + json.dumps({key: value}, separators=(',', ':')), flush=True)


def run(*args, cwd=WORK, **kwargs):
    return subprocess.run(list(args), cwd=cwd, check=True, **kwargs)


def download(url, target, expected):
    target.parent.mkdir(parents=True, exist_ok=True)
    run('curl', '--proto', '=https', '--proto-redir', '=https', '-fsSL',
        '--retry', '5', '--retry-all-errors', '--retry-max-time', '240',
        '--connect-timeout', '12', '--speed-limit', '512', '--speed-time', '30',
        '--max-time', '120', '-o', target, url)
    if digest(target) != expected:
        raise ValueError(f'Hash mismatch for {target.name}')


def available():
    return shutil.disk_usage(WORK).free


def measure(name, command, output=None):
    before = available()
    low = before
    fds = None
    fd_access_denied = False
    all_samples_max = None
    readable_samples = denied_samples = 0
    started = time.monotonic()
    print('FM06_STAGE '+name,flush=True)
    with (output or WORK / f'{name}.log').open('wb') as out, (WORK / f'{name}.err').open('wb') as err:
        proc = subprocess.Popen(command, cwd=WORK, stdout=out, stderr=err)
        while True:
            low = min(low, available())
            try:
                count = len(os.listdir(f'/proc/{proc.pid}/fd'))
                readable_samples += 1
                all_samples_max = count if all_samples_max is None else max(count, all_samples_max)
                if not fd_access_denied:
                    fds = count if fds is None else max(fds, count)
            except PermissionError:
                fd_access_denied = True
                denied_samples += 1
            except FileNotFoundError:
                pass
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                proc.returncode = os.waitstatus_to_exitcode(status)
                break
            time.sleep(.25)
    record = dict(argv=list(map(str, command)), exit=proc.returncode,
                  wall_seconds=round(time.monotonic()-started, 3),
                  user_seconds=usage.ru_utime, system_seconds=usage.ru_stime,
                  max_rss_bytes=usage.ru_maxrss*1024, sampled_process_fds=fds,
                  fd_sampling_permission_denied=fd_access_denied,
                  all_samples_max_fds=all_samples_max, readable_fd_samples=readable_samples,
                  denied_fd_samples=denied_samples,
                  disk_free_start=before, disk_free_min=min(low, available()), disk_free_end=available())
    STAGES[name] = record
    report(name, record)
    if output is None:
        print((WORK/f'{name}.log').read_text()[-1800:], flush=True)
    print((WORK/f'{name}.err').read_text()[-1200:], flush=True)
    return proc.returncode


def checkout_at(url, rev, directory):
    directory.mkdir(parents=True, exist_ok=True)
    run('git', 'init', '-q', cwd=directory)
    run('git', 'remote', 'add', 'origin', url, cwd=directory)
    run('git', 'fetch', '-q', '--depth=1', 'origin', rev, cwd=directory)
    run('git', 'checkout', '-q', '--detach', 'FETCH_HEAD', cwd=directory)
    assert subprocess.check_output(['git','rev-parse','HEAD'], cwd=directory, text=True).strip()==rev


def prepare():
    disk = shutil.disk_usage(WORK)
    host = dict(architecture=platform.machine(), kernel=platform.release(),
                image=os.environ.get('ImageVersion'), runner=os.environ.get('RUNNER_ENVIRONMENT'),
                cpu_count=len(os.sched_getaffinity(0)), memtotal=Path('/proc/meminfo').read_text().splitlines()[0],
                nofile=resource.getrlimit(resource.RLIMIT_NOFILE),
                kernel_file_max=Path('/proc/sys/fs/file-max').read_text().strip(),
                fs_total=disk.total, fs_free=disk.free)
    report('host',host)
    assert host['architecture']=='x86_64' and host['runner']=='github-hosted'
    asset = WORK/'lean.tar.zst'
    download('https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst',
             asset, PINS['linux_release_sha256'])
    run('tar','--zstd','-xf',asset)
    asset.unlink()
    os.environ.update(PATH=str(TOOLS)+os.pathsep+os.environ['PATH'], LEAN_NUM_THREADS='1')
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert '4.36.0' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version
    report('binaries',dict(version=version, sha256={n:digest(TOOLS/n) for n in ('lean','leanexport','leanchecker','con-ron','leantar')}))
    checkout_at('https://github.com/leanprover-community/mathlib4', PINS['mathlib'], MATH)
    pinned={p['name']:p for p in PINS['dependencies']}
    deps=json.loads((MATH/'lake-manifest.json').read_text())['packages']
    for item in deps:
        pin=pinned[item['name']]
        assert item['rev']==pin['rev'] and item['url']==pin['url']
        checkout_at(item['url'],item['rev'],MATH/'.lake/packages'/item['name'])
    run('lake','exe','cache','get','Mathlib',cwd=MATH)
    libpaths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=MATH,text=True).strip()
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[WORK,OVERLAY,*[(MATH/p).resolve() for p in libpaths.split(os.pathsep) if p]]))
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as executor:
        for count, _ in enumerate(executor.map(restore, PINS['modules']), 1):
            if count % 250 == 0 or count == len(PINS['modules']):
                print(f'FM06_RESTORE {count}/{len(PINS["modules"])}',flush=True)
    for owner, source in PINS['owners'].items():
        dest=WORK/source['path']
        download('https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/'+PINS['provider']+'/'+quote(source['path']),dest,source['sha256'])
    report('setup_disk',dict(free=available(), workload_allocated_bytes=int(subprocess.check_output(['du','-s','-B1',str(WORK)]).split()[0])))


def restore(row):
    module,key,filename,checksum=row
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        dest=Path(tmp)
        for sub in ('lib','ir'):
            (dest/sub).mkdir()
        archive=dest/filename
        download('https://rh-cache.taucetiproject.org/artifacts/leanprover-community/riemann-hypothesis/'+filename[:-5]+'.art',archive,checksum)
        batch=[dict(file=str(archive),hash=key,base=[str(dest/'lib'),str(dest/'ir')])]
        run('leantar','--jobs','1','-f','-x','-j','-',input=json.dumps(batch),text=True,capture_output=True)
        module_path=OVERLAY.joinpath(*module.split('.'))
        module_path.parent.mkdir(parents=True,exist_ok=True)
        assert (dest/'lib'/(module_path.name+'.olean')).is_file()
        for part in (dest/'lib').iterdir():
            if part.is_file():
                part.rename(module_path.parent/part.name)


def audit(stream):
    names={0:''}
    roots={}
    axioms=set()
    for line in stream.open('rb'):
        if line.startswith(b'{"in":'):
            obj=json.loads(line)
            val=obj.get('str') or obj['num']
            part=val.get('str',str(val.get('i')))
            prefix=names[val['pre']]
            names[obj['in']]=prefix+'.'+part if prefix else part
        elif line.startswith((b'{"thm":', b'{"def":', b'{"axiom":')):
            kind, obj=next(iter(json.loads(line).items()))
            name=names[obj['name']]
            if kind=='axiom':
                assert not obj['isUnsafe']
                axioms.add(name)
            if name in PINS['targets']:
                assert kind==PINS['root_kinds'][name] and name not in roots and isinstance(obj['value'],int)
                roots[name]=dict(kind=kind,type_id=obj['type'],value_id=obj['value'])
    assert set(roots)==set(PINS['targets']) and sorted(axioms)==PINS['expected_axioms']
    return dict(bytes=stream.stat().st_size,sha256=digest(stream),roots=roots,axiom_declarations=sorted(axioms))


def replay():
    for number,(module, source) in enumerate(PINS['owners'].items(),1):
        target=OVERLAY.joinpath(*module.split('.')).with_suffix('.olean')
        assert measure(f'owner-{number}', ['lean',*PINS['build_flags'],'-o',str(target),source['path']])==0
    (WORK/'BranchReadback.lean').write_text(PINS['harness'])
    assert measure('readback',['lean','-j1','-o','BranchReadback.olean','BranchReadback.lean'])==0
    readback=(WORK/'readback.log').read_text()
    if readback!=PINS['readback']:
        print(''.join(difflib.unified_diff(PINS['readback'].splitlines(keepends=True),
                                        readback.splitlines(keepends=True),
                                        fromfile='frozen-readback',tofile='linux-readback')),flush=True)
        raise ValueError('Joint readback differs from the frozen reference')
    stream=WORK/'branches.ndjson'
    assert measure('export',['leanexport','BranchReadback','--',*PINS['targets']],stream)==0
    summary=audit(stream)
    report('stream',summary)
    stock=measure('leanchecker',['leanchecker','--from-export',stream.name])
    independent=measure('conron',['con-ron','--verified','--jobs=2',stream.name])
    assert stock==independent==0
    assert 'Lean default kernel accepts the solution' in (WORK/'leanchecker.log').read_text()
    verdict = re.search(r'^con-ron: accepted ([1-9][0-9]*) declarations \(\-\-verified\)$', (WORK/'conron.log').read_text(), re.M)
    assert verdict, 'Missing verified con-ron terminal verdict'
    report('acceptance',dict(group=PINS['group']['key'], readback=(WORK/'readback.log').read_text(),
           leanchecker=True, conron_verified=True, declarations=int(verdict[1]), source_sha256={m:digest(WORK/o['path']) for m,o in PINS['owners'].items()}))


def main():
    stop=threading.Event()
    initial=available()
    SAMPLES['low']=initial
    def poll_disk():
        while not stop.wait(.5):
            SAMPLES['low']=min(SAMPLES['low'],available())
    monitor=threading.Thread(target=poll_disk,daemon=True)
    monitor.start()
    began=time.monotonic()
    try:
        prepare()
        report('setup_seconds',round(time.monotonic()-began,3))
        replay()
    finally:
        stop.set()
        monitor.join()
        report('job_measurement',dict(wall_seconds=round(time.monotonic()-began,3),initial_free=initial,
               minimum_free=min(available(),SAMPLES['low']),final_free=available(),disk_sample_seconds=.5,process_fd_sample_seconds=.25))


if __name__=='__main__':
    main()
