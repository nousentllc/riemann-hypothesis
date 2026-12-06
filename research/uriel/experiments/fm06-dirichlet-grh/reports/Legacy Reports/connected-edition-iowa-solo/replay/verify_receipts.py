"""Check the historical kernel judgment and the distinct solo-run disposition."""
import hashlib
import json
from pathlib import Path
import tarfile
from datetime import datetime

from replay_identity import ARCHIVED_COMMIT, AXIOMS, BINARY_SHA, CONRON_COMMIT, CONRON_TEXT, STOCK_TEXT, STREAM_SHA, STREAM_SIZE, TARGET


def read(path):
    return json.loads(path.read_bytes())


def hashed(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def timepoint(text):
    stamp=datetime.fromisoformat(text.replace("Z","+00:00"))
    if stamp.utcoffset() is None or stamp.utcoffset().total_seconds()!=0:
        raise ValueError("Expected a UTC observation")
    return stamp


def verify_windows(observations, protocol_file):
    protocol=read(protocol_file)
    found=observations["matched_windows"]
    if hashed(protocol_file)!="63305b78557cc89e0e919c876df656c9e060ba82a600cd13a480122306cb03cd" or hashed(protocol_file)!=found["protocol_sha256"]:
        raise ValueError("Frozen sampling protocol SHA-256 differs")
    frozen=timepoint(protocol["frozen_utc"])
    start=observations["solo"]["phases"].get("started")
    if found["frozen_utc"]!=protocol["frozen_utc"] or (start and timepoint(start["utc"])<=frozen):
        raise ValueError("The timing of the protocol freeze and launch disagrees")
    history=found["historical"]
    old=history["leanchecker-tuned"]
    for field,pinned in (("start_cpu_seconds","historical_start_cpu_seconds"),("cpu_delta_seconds","historical_cpu_delta_seconds"),
                         ("major_fault_delta","historical_major_fault_delta"),("wall_seconds","historical_wall_seconds")):
        if old[field]!=protocol[pinned]:
            raise ValueError("Historic tuned control differs from the frozen reference")
    if (history["leanchecker"]["major_fault_delta"]!=protocol["historical_default_major_fault_delta"] or
            history["leanchecker"]["cpu_delta_seconds"]!=protocol["historical_default_cpu_delta_seconds"]):
        raise ValueError("Historic default control differs")
    series=observations.get("process_sampler") or {}
    rows=[row for row in series.get("rows",[]) if "target" in row]
    if series and (len(rows)!=series["target_samples"] or len(series["rows"])!=series["samples"]):
        raise ValueError("Supplementary observation counts differ")
    ticks=series.get("clock_ticks_per_second")
    for row in rows:
        obj=row["target"]
        if ticks<=0 or obj["cpu_seconds"]!=(obj["stime_ticks"]+obj["utime_ticks"])/ticks:
            raise ValueError("Reported process CPU differs from its clock-tick counters")
    for a,b in zip(rows,rows[1:]):
        if timepoint(a["utc"])>=timepoint(b["utc"]) or any(a["target"][k]>b["target"][k] for k in ("majflt","minflt","utime_ticks","stime_ticks")):
            raise ValueError("Process time series or counters are unordered")
    i=next((i for i,r in enumerate(rows) if r["target"]["cpu_seconds"]>=old["start_cpu_seconds"]),None)
    if i in (None,0):
        if found["anchor_status"]!="not-bracketed" or any(found[k] is not None for k in ("wall_matched","cpu_matched")):
            raise ValueError("An unbracketed anchor cannot produce a matched comparison")
        return
    anchor=rows[i]
    t0=timepoint(anchor["utc"])
    x=anchor["target"]
    if (found["anchor_status"]!="observed" or found["anchor_utc"]!=anchor["utc"] or
            found["previous_anchor_utc"]!=rows[i-1]["utc"] or found["anchor_cpu_seconds"]!=x["cpu_seconds"]):
        raise ValueError("Selected timing anchor is not the first observed threshold crossing")
    for key,threshold in (("wall_matched",old["wall_seconds"]),("cpu_matched",old["cpu_delta_seconds"])):
        reproduced=None
        maxgap=0
        for j in range(i+1,len(rows)):
            r=rows[j]
            y=r["target"]
            wall=(timepoint(r["utc"])-t0).total_seconds()
            cpu=y["cpu_seconds"]-x["cpu_seconds"]
            gap=(timepoint(r["utc"])-timepoint(rows[j-1]["utc"])).total_seconds()
            maxgap=max(maxgap,gap)
            clock=wall if key=="wall_matched" else cpu
            if clock>=threshold:
                faults=y["majflt"]-x["majflt"]
                reproduced={"start_utc":anchor["utc"],"end_utc":r["utc"],"wall_seconds":wall,"cpu_delta_seconds":round(cpu,6),
                    "major_fault_delta":faults,"minor_fault_delta":y["minflt"]-x["minflt"],"cpu_seconds_per_wall_second":cpu/wall,
                    "major_faults_per_wall_second":faults/wall,"endpoint_overshoot_seconds":round(clock-threshold,6),
                    "maximum_sampling_gap_seconds":maxgap,"observed_intervals":j-i}
                break
        if reproduced!=found[key]:
            raise ValueError("Frozen window disagrees with the included per-sample process measurements")


def verify(directory):
    old=directory/"replay/original"
    evidence=read(directory/"Solo-evidence.json")
    verify_windows(evidence,directory/"replay/solo/window-protocol.json")
    prior=evidence["historical_edition"]
    if prior["commit"]!=ARCHIVED_COMMIT:
        raise ValueError("Unrecognized archived edition")
    for name,digest in prior["file_sha256"].items():
        if Path(name).is_absolute() or ".." in Path(name).parts or hashed(old/name)!=digest:
            raise ValueError("Historical file identity differs")
    v=read(old/"checkpoints/conron-source-verdict.json")["value"]
    audit=read(old/"checkpoints/audited-stream.json")["value"]
    rb=read(old/"checkpoints/provider-readback.json")["value"]
    if (set(audit["roots"])!={TARGET} or audit["roots"][TARGET]["kind"]!="thm" or audit["sha256"]!=STREAM_SHA
            or audit["bytes"]!=STREAM_SIZE or audit["axiom_declarations"]!=AXIOMS
            or rb!={"target":TARGET,"type_name":"DirichletLNonvanishingRightOfHalf","axioms":AXIOMS}
            or v["sha256"]!=STREAM_SHA or v["commit"]!=CONRON_COMMIT or v["verdict"]!=CONRON_TEXT
            or v["accepted"] is not True or type(v["exit"]) is not int or v["exit"]!=0
            or (old/"conron-source.log").read_text().splitlines()!=[CONRON_TEXT]
            or hashed(old/"conron-source.log")!=v["stdout_sha256"]):
        raise ValueError("Historical source-built independent verdict or shared proof identity differs")
    data=evidence["solo"]
    files=data["files"]
    for name,digest in files.items():
        if Path(name).is_absolute() or ".." in Path(name).parts or hashed(directory/"replay/solo"/name)!=digest:
            raise ValueError("Solo receipt hash differs for "+name)
    controls=read(directory/"replay/solo/local-controls.json")
    if (controls["fixture_sha256"]!="885dce1a5cccbd4b6bd0f236364170a4e97fdcc10236f9f3a5267440d9ff71b1"
            or controls["positive"]["stdout"]!=STOCK_TEXT or controls["positive"]["exit"]!=0
            or controls["negative"]["accepted"] is not False or controls["negative"]["exit"]!=1
            or "declaration type mismatch" not in controls["negative"]["stdout"]
            or controls["altered_archive_digest_refused"] is not True or controls["duplicate_approval_refused"] is not True):
        raise ValueError("The two kernel controls and two driver controls differ from their observed results")
    with tarfile.open(directory/"replay/solo/FM06-solo-stock-runner.tar.gz","r:gz") as archive:
        if set(archive.getnames())!={"README.md","SHA256SUMS","fm06-solo.service","install.sh","pack.py","runtime.sha256","smoke.ndjson","solo.py","verify_controls.py"}:
            raise ValueError("Unexpected source package inventory")
        for line in archive.extractfile("SHA256SUMS").read().decode().splitlines():
            digest,name=line.split(None,1)
            if hashlib.sha256(archive.extractfile(name).read()).hexdigest()!=digest:
                raise ValueError("Runner file differs from internal manifest")
        fixture=archive.extractfile("smoke.ndjson").read()
        if hashlib.sha256(fixture).hexdigest()!=controls["fixture_sha256"]:
            raise ValueError("The supplied fixture differs from the locally checked input")
    setup=evidence["operational_evidence"].get("observed_setup",{})
    local=setup.get("linux_allocator_control")
    if local:
        if (local["binary_sha256"]!=BINARY_SHA or local["fixture_sha256"]!=controls["fixture_sha256"]
            or local["fixture_bytes"]!=len(fixture) or local["fixture_lines"]!=len(fixture.splitlines())
            or local["source_sha256"] not in evidence["operational_source_sha256"]
            or len(local["observations"])!=2):
            raise ValueError("The identified Linux allocator control fixture or runtime differs")
        for row,label,count in zip(local["observations"],("default","tuned"),(10000,1000000)):
            supplied=row["environment"].get("MIMALLOC_GENERIC_COLLECT")
            if (row["condition"]!=label or row["generic_collect"]!=count or row["exit"]!=0
                or row["stdout"].splitlines()!=[STOCK_TEXT]
                or [x.strip() for x in row["diagnostic_lines"]]!=[f"option 'generic_collect': {count}"]
                or supplied!=(None if label=="default" else str(count))):
                raise ValueError("Linux allocator readback disagrees with the default or tuned control")
    if data["status"]=="accepted":
        received=read(directory/"replay/solo/verdict.json")
        if (type(received["exit"]) is not int or received["exit"]!=0 or received["accepted"] is not True
                or received["verdict"]!=STOCK_TEXT or received["stream_sha256"]!=STREAM_SHA
                or received["postcheck_sha256"]!=STREAM_SHA or received["binary_sha256"]!=BINARY_SHA):
            raise ValueError("Solo acceptance lacks the exact exit, proof rehash or stock executable")
        pre=read(directory/"replay/solo/preflight.json")
        start=read(directory/"replay/solo/started.json")
        end=read(directory/"replay/solo/checker-exit.json")
        if (pre["stream_sha256"]!=STREAM_SHA or pre["stream_bytes"]!=STREAM_SIZE or start["stream_sha256"]!=STREAM_SHA
                or any(r["binary_sha256"]!=BINARY_SHA for r in (pre,start,end)) or start["LEAN_NUM_THREADS"]!="1"
                or start["MIMALLOC_GENERIC_COLLECT"]!="1000000" or received.get("stream_identity_stable") is not True
                or start["argv"]!=["leanchecker","--from-export","provider.ndjson"]
                or any(end[k]!=received[k] for k in ("exit","measurement","stdout_sha256","stderr_sha256","verdict"))
                or any(hashed(directory/"replay/solo"/n)!=received[k] for n,k in (("leanchecker.log","stdout_sha256"),("leanchecker.err","stderr_sha256")))):
            raise ValueError("Solo start, exit, stable stream or output digests disagree")
        if (directory/"replay/solo/leanchecker.log").read_text().splitlines().count(STOCK_TEXT)!=1:
            raise ValueError("Retained stock stdout does not reproduce the unique affirmative diagnostic")
    if data["status"]=="censored":
        phases=data["phases"]
        required={"runtime-ready","preflight","started"}
        if not required.issubset(phases) or any(k in phases for k in ("checker-exit","verdict")):
            raise ValueError("Censoring requires a start on an identified stream and no observed exit")
        pre,start=phases["preflight"],phases["started"]
        if (any(v["stream_sha256"]!=STREAM_SHA or v["stream_bytes"]!=STREAM_SIZE or v["binary_sha256"]!=BINARY_SHA for v in (pre,start))
              or start["argv"]!=["leanchecker","--from-export","provider.ndjson"] or start["LEAN_NUM_THREADS"]!="1" or start["MIMALLOC_GENERIC_COLLECT"]!="1000000"):
            raise ValueError("The censored stock process is not bound to the identified provider input")
        op=evidence["operational_evidence"]
        censor=op.get("censoring")
        if censor:
            operation=op["deletion_operation"]
            last=data["progress"][-1]
            if (censor["cause"]!="Google Cloud Spot preemption" or operation["type"]!="Instance preempted" or
                    operation["initiator"]!="system" or operation["status"]!="DONE" or
                    operation["source_sha256"] not in evidence["operational_source_sha256"] or
                    censor["last_wrapper_utc"]!=last["utc"] or censor["last_wrapper_wall_seconds"]!=last["wall_seconds"] or
                    censor["stock_checker_exit_observed"] is not False):
                raise ValueError("The preemption source does not reproduce this observation cutoff")
            for key,when in (("seconds_to_preemption_start","started_utc"),("seconds_to_preemption_finish","finished_utc")):
                delta=(timepoint(operation[when])-timepoint(last["utc"])).total_seconds()
                if delta<0 or round(delta,3)!=censor[key]:
                    raise ValueError("Censoring timing differs from the dated receipts")
            for k in ("leanchecker.log","leanchecker.err"):
                if (directory/"replay/solo"/k).read_bytes()!=b"":
                    raise ValueError("A full-checker output was recorded after a claimed empty observation")
    joined=data["status"]=="accepted"
    if evidence["both_implementation_families_accepted"] is not joined:
        raise ValueError("Different checker families must accept the same proof before their results can be joined")
    print(json.dumps({"theorem":TARGET,"proof_bytes":STREAM_SIZE,"archived_source_conron":"accepted",
                      "solo_stock":data["status"],"implementation_pair_accepted":joined,
                      "archived_files_verified":len(prior["file_sha256"]),"solo_files_verified":len(files)},indent=2))


if __name__=="__main__":
    verify(Path(__file__).resolve().parents[1])
