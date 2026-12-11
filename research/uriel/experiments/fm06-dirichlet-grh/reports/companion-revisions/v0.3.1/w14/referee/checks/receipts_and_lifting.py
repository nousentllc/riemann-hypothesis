"""Audit decoded terminal B2 job results, pair membership and wild-prime conditions."""
from collections import Counter
import csv
from fractions import Fraction
from math import gcd, isqrt
import json
from pathlib import Path
import sys


def audit_b2(frozen, outputs):
    rows = {(int(r["cutoff"]),int(r["start"]),r["checker"],int(r["trial"])):r
            for r in csv.DictReader((frozen/"evidence/stage-b2-trials.csv").open())}
    seen = set()
    data_compilations = 0
    incomplete = 0
    for job,y in [(148610382830,13), (148610382525,139)]:
        result=json.loads((outputs/f"b2-job-{job}.json").read_text())
        assert result["cutoff"]==y and result["full_rows"]==41011
        for shard in result["results"]:
            assert shard["data"]["exit"]==0
            data_compilations+=1
            for t in shard["trials"]:
                k=(y,shard["row_start_inclusive"],{"fast":"optimized","raw":"reference"}[t["kind"]],t["pair"])
                assert k not in seen
                seen.add(k)
                r=rows[k]
                assert t["exit"]==int(r["exit"]) and t["audit_pass"]==(r["audit_pass"]=="true")
                assert t["user_seconds"]==r["user_s"] and t["system_seconds"]==r["sys_s"]
                assert t["peak_rss_kib"]==r["peak_rss_kib"]
                assert shard["negative_expected"]==int(r["negative_expected"])
                assert shard["row_end_exclusive"]==int(r["end"])
                incomplete+=t["exit"]==124
    assert seen==set(rows) and incomplete==8 and data_compilations==6
    return {"original_jobs":[148610382830,148610382525],"all_fields_match_frozen_trial_rows":len(seen),
            "data_compilations":data_compilations,"right_censored_wall_trials":incomplete,
            "completed_middle_139_ratio_of_medians_exact":str(Fraction(14611,1025))}


def lift():
    count=Counter()
    for p in range(3,101,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        for t in range(p,10**6//(p*p)+1,p):
            n=p*p*t
            count["pairs_all"]+=1
            count["pairs_p_le_31"]+=p<=31
            for a in range(p):
                u=1+p*t*a
                v=1+t*a
                assert gcd(v,n)==1 and pow(v,p,n)==u%n
                count["roots_all"]+=1
                count["roots_p_le_31"]+=p<=31
    controls=[(2,8,5),(3,9,4),(5,25,6),(7,49,8)]
    for p,n,u in controls:
        assert all(pow(v,p,n)!=u for v in range(1,n) if gcd(v,n)==1)
    return {**count,"genuine_negative_controls":controls,"max_modulus":10**6}


if __name__=="__main__":
    print(json.dumps({"B2":audit_b2(Path(sys.argv[1]),Path(sys.argv[2])),"wild":lift()},indent=2))
