"""Check local Lean tools and source files against the prior independent FM-06 inventory."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def sha_file(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src,'sha256').hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bin',type=Path,required=True)
    p.add_argument('--lls',type=Path,required=True)
    p.add_argument('--records',type=Path,required=True)
    args=p.parse_args()
    original=json.loads((args.records/'analytic/toolchain.json').read_text())
    for name,digest in original['sha256'].items():
        assert sha_file(args.bin/name)==digest,(name,digest)
    required=['lean-toolchain','lake-manifest.json','lakefile.toml','LLSCheck.lean','LLS/Bach2/Sound.lean','LLS/Compute2/C2_11.lean','LLS/Compute2/C2_12.lean','LLS/Compute2/C2_13.lean','LLS/Compute2/C2_14.lean','LLS/Bach2/Core.lean','LLS/Bach2/Main2.lean','LLS/Bach2/Finite2.lean','scripts/emit_chunks2.py']
    verified=json.loads((args.records/'baseline/evidence/verified-source-files.json').read_text())
    expected={row['path']:row['sha256'] for row in verified if row['package']=='LLS'}
    matches={name:sha_file(args.lls/name) for name in required}
    for name,digest in matches.items():
        assert expected[name]==digest,name
    for name in ['AnkenyCheck.lean','Ankeny/Checker.lean']:
        file=args.lls/'.lake/packages/Ankeny'/name
        pin=next(row for row in verified if row['package']=='Ankeny' and row['path']==name)
        matches['Ankeny/'+name]=sha_file(file)
        assert matches['Ankeny/'+name]==pin['sha256'],name
    version=subprocess.check_output([str((args.bin/'lean').resolve()),'--version'],text=True).strip()
    assert version==original['lean_version']
    print(json.dumps({'lean_version':version,'binary_sha256':original['sha256'],'LLS_commit':'649ccd812871bba1c41e7a9783ac267d4bdce574','source_sha256':matches},indent=2))


if __name__=='__main__':
    main()
