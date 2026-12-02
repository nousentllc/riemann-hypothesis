"""Finite-population expansion of the prespecified, source-size-stratified archive measurements."""
import argparse
import ctypes
import json
import math
from pathlib import Path
import statistics
from provider_restore import PARTS,RUNTIME,load,write,sha

def compressed_size(path,lib,algorithm):
    src=path.read_bytes(); capacity=len(src)+4096
    dst=ctypes.create_string_buffer(capacity)
    n=lib.compression_encode_buffer(dst,capacity,src,len(src),None,algorithm)
    if not n: raise ValueError("Compression failed for "+path.name)
    return min(n,len(src))
def measure(work):
    plan=load(work/"plan.json"); by_module={}
    for f in (work/"measurements").glob("*.json"):
        x=load(f);by_module[x["module"]]=x
    comp=ctypes.CDLL("/usr/lib/libcompression.dylib")
    comp.compression_encode_buffer.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_int]
    comp.compression_encode_buffer.restype=ctypes.c_size_t
    strata=[]; sample=[]
    for group in plan["strata"]:
        measurements=[]
        for name in group["modules"]:
            v=by_module[name];lib=work/"objects"/v["filename"][:-5]/"lib"
            files=[lib/(name.split(".")[-1]+s) for s in v["parts"]]
            lzfse=sum(compressed_size(f,comp,0x801) for f in files)
            lzma=sum(compressed_size(f,comp,0x306) for f in files)
            rec=dict(module=name,stratum=group["log2_source_bytes"],archive=v["archive_bytes"],proof_objects=v["lean_object_bytes"],
                     proof_and_ir=sum(r["bytes"] for r in v["parts"].values()),whole=v["all_restored_bytes"],lzfse_payload=lzfse,lzma_payload=lzma)
            measurements.append(rec);sample.append(rec)
        ns=len(measurements);N=group["population"];assert ns==group["draw"]
        summary={}
        for key in ("archive","proof_objects","proof_and_ir","whole","lzfse_payload","lzma_payload"):
            values=[v[key] for v in measurements]
            variance=statistics.variance(values) if ns>1 else 0
            summary[key]=dict(total=N*statistics.mean(values),variance=(1-ns/N)*N*N*variance/ns,
                              sample_min=min(values),sample_max=max(values))
        strata.append(dict(stratum=group["log2_source_bytes"],N=N,n=ns,estimates=summary))
    estimates={key:dict(total_bytes=round(sum(v["estimates"][key]["total"] for v in strata)),
                        sampling_se_bytes=round(math.sqrt(sum(v["estimates"][key]["variance"] for v in strata))))
               for key in strata[0]["estimates"]}
    write(work/"storage-sample.json",sample)
    write(work/"storage-estimates.json",dict(plan_sha256=sha(work/"plan.json"),sample_sha256=sha(work/"storage-sample.json"),
          strata=strata,estimates=estimates,population=plan["population"],matched=len(sample),
          scope="Fixed-seed hash ranks model equal-probability sampling within source-size strata. Standard errors are descriptive under that model. Compressed representations are per-file payload only; image metadata, filesystem allocation, caches, exports, RAM and swap are additional."))
    print(estimates)
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--work",type=Path,required=True);measure(parser.parse_args().work)
