"""Check every declaration serialized into the extension against the export used to build it."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

EXPR_KEYS={"ie","arg","fn","body","type","value","struct","rhs"}

def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

def relocate(v,base,key=""):
    if isinstance(v,dict):return {k:relocate(value,base,k) for k,value in v.items()}
    if isinstance(v,list):return [relocate(x,base,key) for x in v]
    if key in EXPR_KEYS:
        if type(v) is not int or v<base:raise ValueError(("reference outside extension",key,v))
        return v-base
    return v

def main(o):
    ident=json.loads(o.identity.read_text())
    if sha(o.suffix)!=ident["suffix_sha256"]:raise ValueError("Unexpected suffix")
    first=json.loads(o.counts.read_text())["expressions"]
    appended=0
    with tempfile.TemporaryFile() as receipt, subprocess.Popen([o.binary,o.reference],stdin=subprocess.PIPE,stdout=receipt) as checker:
        target=checker.stdin
        with subprocess.Popen(["zstd","-dc",o.index],stdout=subprocess.PIPE) as index:
            # The prior proof supplies names and universes. No extension expression can point to an earlier expression index.
            for raw in index.stdout:
                if raw.startswith((b'{"in":',b'{"il":')):target.write(raw)
            if index.wait():raise ValueError("Index read")
        with o.suffix.open("rb") as suffix:
            for line in suffix:
                row=json.loads(line)
                if "ie" not in row and "il" not in row and "in" not in row:
                    if len(row)!=1 or not ({"thm","def"} & row.keys()):raise ValueError("Unexpected record in suffix")
                    appended+=1
                target.write(json.dumps(relocate(row,first),sort_keys=True,separators=(",",":")).encode()+b"\n")
        target.close()
        if checker.wait():raise ValueError("Structural comparison failed")
        receipt.seek(0);result=json.load(receipt)
    result.update(physical_extension_declarations=appended,frozen_full_sha256=ident["sha256"],suffix_sha256=sha(o.suffix),
            reference_sha256=sha(o.reference),base_index_zstd_sha256=sha(o.index),expression_offset=first,
            scope="Exact name, type, proof body and declaration data for every definition and theorem physically added by the extension.")
    o.output.write_text(json.dumps(result,indent=2)+"\n")
    if result["common_declarations"]!=appended or result["identical_declarations"]!=appended:
        raise ValueError("Mismatch or absent declaration")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("reference","binary","index","counts","identity","suffix","output"):p.add_argument("--"+k,type=Path,required=True)
    main(p.parse_args())
