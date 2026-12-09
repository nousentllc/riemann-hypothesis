#!/usr/bin/env python3
import hashlib,json,pathlib,shutil,sys,zipfile
P=pathlib.Path
report,proof,replay,receipts,out=map(P,sys.argv[1:])
stage=out/"package";stage.mkdir()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def copy(src,dst):
    dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
def need(ok,msg):
    if not ok: raise ValueError(msg)
def member(z,name):
    hits=[n for n in z.namelist() if n==name or n.endswith("/"+name)]
    need(len(hits)==1,"receipt member "+name);return z.read(hits[0])
for n in ("Report.tex","Report.pdf","README.md","CLAIM-LEDGER.md","reproduce.sh","package.py"):
    copy(report/n,stage/n)
for n in ("ConductorReduction.lean","audit.py","test_audit.py"):
    copy(proof/n,stage/"proof"/n)
for n in ("roots.txt","inspect_export.py"):
    copy(replay/n,stage/"proof"/n)
(stage/"proof"/"lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
(stage/"proof"/"lakefile.lean").write_text('import Lake\nopen Lake DSL\npackage fm06_obstruction where\nrequire mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"\n')
pins={"source.zip":"1999a537b852888be14b9298649f8821defa41d60bee5cd26bbf8f97f48867bc","replay.zip":"1e2be58961edb93f887affb9a0c5679b605cdc5d648390034dd02a772823d661"}
for name,digest in pins.items():
    p=receipts/name;need(sha(p)==digest,"receipt hash "+name)
    with zipfile.ZipFile(p) as z:
        need(z.testzip() is None,"ZIP CRC")
        v=json.loads(member(z,"verdict.json"))
        need(v["kernel_checked_targets"]==43 and v["commit"]=="a6bba169f68508ab6d7865182f8c8a4a43907fb2","verdict")
        need(v["source_sha256"]==sha(stage/"proof"/"ConductorReduction.lean"),"source")
        need(v["audit_sha256"]==sha(stage/"proof"/"audit.py"),"audit")
        need(set(v["axioms"])==set((stage/"proof"/"roots.txt").read_text().splitlines()),"roots")
        need(all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in v["axioms"].values()),"axioms")
        if name=="replay.zip":
            i=json.loads(member(z,"export-inventory.json"))
            need(i["sha256"]=="2f7a1dcdd01dcc805dc2f8cdba5c8f1088a1412dad93b20c4c787ffa658ef172" and i["bytes"]==385219975 and i["records"]==7124347,"export identity")
            need(set(i["roots"])==set(v["axioms"]),"serialized roots")
            need(set(i["axiom_declarations"])=={"propext","Classical.choice","Quot.sound"},"serialized axioms")
            need(b"Lean default kernel accepts the solution" in member(z,"stock.log"),"stock")
            need(b"con-ron: accepted 56578 declarations (--verified)" in member(z,"con-ron.log"),"conron")
            need(b": OK" in member(z,"after-stock.log") and b": OK" in member(z,"after-con-ron.log"),"hash rechecks")
            (stage/"proof"/"lake-manifest.json").write_bytes(member(z,"lake-manifest.json"))
    copy(p,stage/"receipts"/name)
files=sorted(p for p in stage.rglob("*") if p.is_file())
(stage/"SHA256SUMS").write_text("".join(f"{sha(p)}  {p.relative_to(stage)}\n" for p in files))
with zipfile.ZipFile(out/"Reproducibility.zip","w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in sorted(p for p in stage.rglob("*") if p.is_file()):
        info=zipfile.ZipInfo(str(p.relative_to(stage)),date_time=(2026,12,9,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,p.read_bytes(),compresslevel=9)
with zipfile.ZipFile(out/"Reproducibility.zip") as z:
    need(z.testzip() is None,"package ZIP")
    need(set(z.namelist())=={str(p.relative_to(stage)) for p in stage.rglob("*") if p.is_file()},"package inventory")
    for line in z.read("SHA256SUMS").decode().splitlines():
        digest,name=line.split("  ",1);need(hashlib.sha256(z.read(name)).hexdigest()==digest,"package hash "+name)
print("PASS: original receipt bytes, source and replay inventories, both checker outcomes and complete package manifest")
