"""Summarize the first RSS growth phase on the two on-demand Iowa proof streams."""
import argparse
import csv
from datetime import datetime
import hashlib
import json
from pathlib import Path
from statistics import median, linear_regression

def summarize(samples):
    base=[rss for t,rss in samples if 25<=t<=80]
    level=median(base)
    def crossing(cut):
        for i in range(len(samples)-2):
            if samples[i][0]>=80 and all(rss>cut for _,rss in samples[i:i+3]):
                return samples[i-1][0],samples[i][0]
        raise ValueError(cut)
    band={}
    for lo,hi in [(90,200),(100,180)]:
        a=next(i for i,(t,rss) in enumerate(samples) if t>80 and rss>=lo)
        b=next(i for i,(t,rss) in enumerate(samples) if i>a and rss>=hi)
        segment=samples[a:b+1]
        fit=linear_regression(*zip(*segment))
        band[f"{lo}-{hi}"]={"samples":len(segment),"start_min":segment[0][0],"end_min":segment[-1][0],"MiB_per_second":fit.slope*1024/60}
    return {"samples":len(samples),"baseline_25_to_80_min":{"n":len(base),"median_GiB":level,"range_GiB":[min(base),max(base)]},"crossing_plus_1_GiB_min":crossing(level+1),"crossing_plus_5_GiB_min":crossing(level+5),"growth":band}

def main(a):
    args=[a.provider_csv,a.application_csv,a.application_start]
    meta={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in args}
    with a.provider_csv.open() as f: provider=[(60*float(r["hours"]),float(r["rss_gib"])) for r in csv.DictReader(f)]
    start=datetime.fromisoformat(json.loads(a.application_start.read_text())["utc"])
    with a.application_csv.open() as f:
        pair=[((datetime.fromisoformat(r["utc"])-start).total_seconds()/60,int(r["rss_bytes"])/2**30) for r in csv.DictReader(f) if r["target"]=="three-axiom.ndjson" and r["worker"]=="leanchecker" and r["pid"]=="68634" and r["rss_bytes"]]
    result={"source_sha256":meta,"clock":"wall minutes since checker launch","onset":"first of three consecutive above-threshold samples after minute 80, bracketed by the previous observation","fit":"ordinary least squares on samples from first crossing lower RSS threshold after minute 80 through first crossing upper threshold","provider":summarize(provider),"bach_and_miller":summarize(pair)}
    a.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("provider-csv","application-csv","application-start","output"):p.add_argument("--"+name,type=Path,required=True)
    main(p.parse_args())
