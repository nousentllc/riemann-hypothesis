"""Derive the next exact wrapper import set and project storage for its uncached modules."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import json
import shutil
import statistics
import tarfile

from provider_restore import HEADERS, SOURCE, closure, load, manifest, sha, write


def plan(work, previous, probe, module_list, output):
    inputs = previous / "w02-inputs"
    headers = previous / "w02-graph/import-headers.jsonl"
    source = inputs / "provider-source.tar.gz"
    if sha(headers) != HEADERS or sha(source) != SOURCE:
        raise ValueError("Unexpected source graph or archive")
    with headers.open() as stream:
        graph = dict(map(json.loads, stream))
    event = load(probe)
    last = event["events"][-1]
    names = closure(graph,last["missing"]) - set(event["supplied_modules"])
    if len(names) != last["additional"]:
        raise ValueError("Computed dependency set differs from the wrapper receipt")
    rows = manifest(inputs)
    missing = {n for n in names if not (work/"measurements"/(rows[n][1]+".json")).is_file()}
    strata = Counter()
    with tarfile.open(source,"r|gz") as archive:
        for entry in archive:
            path = entry.name.split("/",2)
            if len(path) == 3 and path[1]=="src" and path[2].endswith(".lean"):
                name = path[2][:-5].replace("/",".")
                if name in missing:
                    strata[entry.size.bit_length()-1] += 1
    if sum(strata.values()) != len(missing):
        raise ValueError("Missing source-size stratum")
    sample = defaultdict(list)
    for row in load(work/"storage-sample.json"):
        sample[row["stratum"]].append(row)
    estimated = {metric:round(sum(count*statistics.mean(v[metric] for v in sample[h])
                                  for h,count in strata.items()))
                 for metric in ("whole","archive","lzfse_payload","lzma_payload")}
    result = dict(missing=last["missing"], supplied=last["supplied"], additional=len(names),
                  uncached=len(missing), target_strata=dict(sorted(strata.items())), projected_bytes=estimated,
                  free_bytes_at_check=shutil.disk_usage(work).free, source_archive_sha256=SOURCE,
                  import_headers_sha256=HEADERS,scope="Post-stratified size projection for the uncached subset using the prior 384-module sample. Local filesystem metadata, concurrent loads, swap and export scratch are additional; subset means may differ from the stratum-wide means.")
    write(module_list,sorted(names))
    write(output,result)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("work","previous","probe","list","out"):
        parser.add_argument("--"+arg,type=Path,required=True)
    a=parser.parse_args()
    plan(a.work,a.previous,a.probe,a.list,a.out)
