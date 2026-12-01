"""Record the executable and local import identities used by a campaign run."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin',type=Path,required=True)
    parser.add_argument('--lls',type=Path,required=True)
    parser.add_argument('--prior',type=Path,action='append',required=True)
    parser.add_argument('--chunk11-preflight',type=Path,required=True)
    options=parser.parse_args()
    old=json.loads(options.chunk11_preflight.read_text())
    binaries={name:sha(options.bin/name) for name in ('lean','leanexport','leanchecker','con-ron')}
    assert binaries==old['binary_sha256']
    root=options.lls
    paths=['lean-toolchain','lake-manifest.json','lakefile.toml','LLSCheck.lean','LLS/Bach2/Sound.lean',
           'LLS/Bach2/Main2.lean','.lake/packages/Ankeny/AnkenyCheck.lean',
           *(f'LLS/Compute2/C2_{n}.lean' for n in range(15))]
    sources={name:sha(root/name) for name in paths}
    for name,want in old['source_sha256'].items():
        if name in sources:
            assert sources[name]==want,name
    located={}
    queue=list(Path.cwd().glob('*.lean'))
    for file in queue:
        for name in re.findall(r'^import (\S+)',file.read_text(),re.M):
            if name in located:
                continue
            f=next((d/(name+'.lean') for d in options.prior if (d/(name+'.lean')).is_file() and (d/(name+'.olean')).is_file()),None)
            if f:
                located[name]={'source_sha256':sha(f),'olean_sha256':sha(f.with_suffix('.olean'))}
                queue.append(f)
    lean=subprocess.check_output([str(options.bin/'lean'),'--version'],text=True).strip()
    record=dict(LLS_commit=old['LLS_commit'],lean_version=lean,binaries=binaries,source_sha256=sources,prior_local_modules=located)
    Path('preflight-lower.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
    print(len(located),len(sources),flush=True)


if __name__=='__main__':
    main()
