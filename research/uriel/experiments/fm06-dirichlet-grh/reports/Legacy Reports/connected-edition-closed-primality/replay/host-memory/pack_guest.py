"""Append a read-only checker experiment to the Debian installer initramfs."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
from datetime import datetime,timezone
import json

HERE=Path(__file__).resolve().parent
CHECKED={"kernel":"0c57da85c644612106cba32d3528151c73b752ad72eb0f20b898f677406e5e65",
         "initrd.gz":"f4a107c98f557563d7129926a2c5314889cc5f1a2561d9a0b4eb916d749e6a1c",
         "time.deb":"79ea009c4785d294ac17150e7cf5c5f32d04ab6a52f121c114770d5381e0d597",
         "lean.tar.zst":"35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726"}
def digest(path):
    with path.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def main(work,proof):
    for k,h in CHECKED.items():
        if digest(work/k)!=h:raise ValueError(k)
    if digest(proof)!="4683e113851e1c800dc7b0d563e7a3eff3acba7dc58e2c5d951cc35048c79260":raise ValueError("Mismatched proof")
    tree=work/"overlay"
    tree.mkdir(exist_ok=True)
    source=work/"lean-4.36.0-linux_aarch64"
    roots={"study/bin/leanchecker":source/"bin/leanchecker","study/time":work/"gnu-time","study/proof.ndjson":proof,"fm06-init":HERE/"guest-init.sh"}
    for f in (source/"lib").rglob("*"):
        if not f.is_dir():roots["study/"+f.relative_to(source).as_posix()]=f
    for dest,src in roots.items():
        target=tree/dest
        target.parent.mkdir(exist_ok=True,parents=True)
        if target.is_symlink() or target.exists():target.unlink()
        if src.is_symlink():os.symlink(os.readlink(src),target)
        else:
            try:os.link(src,target)
            except OSError:shutil.copyfile(src,target)
        if dest=="fm06-init" and not target.stat().st_mode & 0o111:
            # A ZIP checkout may omit executable permission bits.
            target.unlink();shutil.copyfile(src,target);target.chmod(0o755)
    inputs=[str(f.relative_to(tree)) for f in sorted(tree.rglob("*"))]
    final=work/"experiment.cpio.gz"
    with final.open("wb") as out:
        with (work/"initrd.gz").open("rb") as orig:shutil.copyfileobj(orig,out)
        with tempfile.TemporaryFile() as raw:
            subprocess.run(["/usr/bin/cpio","-o","-H","newc"],input=("\n".join(inputs)+"\n").encode(),cwd=tree,stdout=raw,check=True)
            raw.seek(0)
            with gzip.GzipFile(fileobj=out,mode="wb",compresslevel=1,mtime=0) as compressed:shutil.copyfileobj(raw,compressed)
    (work/"inputs.json").write_text(json.dumps(dict(source_sha256=CHECKED,proof_sha256=digest(proof),checker_sha256=digest(source/"bin/leanchecker"),
              init_sha256=digest(HERE/"guest-init.sh"),guest_ram_bytes=3*2**30,guest_vcpus=2,network_devices=0,writable_disks=0),indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path);p.add_argument("proof",type=Path)
    a=p.parse_args();main(a.work.resolve(),a.proof.resolve())
