"""Read back a case-sensitive compressed workspace image and repeat an identical stock import."""
import argparse
from pathlib import Path
import plistlib
import subprocess
import sys
from probe_imports import environment
from provider_restore import load, sha, write
from replay_branches import CHILD, measured

def compare(a):
    root=a.work.resolve(); ctrl=root/"compression-control"; src=root/"runs/child/lib"; img=ctrl/"child-readonly.dmg"; mounted=ctrl/"mounted-child"
    if not (mounted/"CompanionTheory").is_dir():raise ValueError("Attach the control image at mounted-child first")
    seen=[];length=0; proof_bytes=0
    for path in sorted(src.rglob("*")):
        if not path.is_file():continue
        rel=path.relative_to(src); dst=mounted/rel
        assert dst.stat().st_size==path.stat().st_size and sha(dst)==sha(path),str(rel)
        if path.name.endswith((".olean",".olean.server",".olean.private")):proof_bytes+=path.stat().st_size
        seen.append(str(rel));length+=path.stat().st_size
    assert sum(n.endswith(".olean") for n in seen)==2620
    entries=plistlib.loads((ctrl/"attach.plist").read_bytes())["system-entities"]
    assert any(Path(v.get("mount-point","_"))==mounted for v in entries)
    image_info=subprocess.check_output(["hdiutil","imageinfo","-plist",str(img)])
    info=plistlib.loads(image_info); assert info["Format"]=="ULFO"
    jobs={}
    for label,lib in (("expanded",src),("image",mounted)):
        build=ctrl/label; ev=build/"evidence"; ev.mkdir(parents=True,exist_ok=True)
        (build/"ChildImport.lean").write_text("import "+CHILD+"\n")
        env=environment(a,lib)
        jobs[label]=measured("lean",[a.bin.resolve()/"lean","-j1","-o","ChildImport.olean","ChildImport.lean"],build,env,ev)
    write(ctrl/"result.json",dict(format=info["Format"],module=CHILD,project_modules=2620,
          payload_files=len(seen),source_payload_bytes=length,proof_object_bytes=proof_bytes,
          image_bytes=img.stat().st_size,image_sha256=sha(img),imports=jobs,all_payload_files_identical=True))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for n in ("work","previous","lls","bin"):p.add_argument("--"+n,type=Path,required=True)
    compare(p.parse_args())
