"""Verify the public Iowa receipt summary and available unmodified checker output."""
import hashlib
import json
from pathlib import Path
import re


def verify(directory):
    summary=json.loads((directory/"Iowa-evidence.json").read_bytes())
    pins=json.loads((directory/"replay/inputs.json").read_bytes())
    expected="d9fe9955551735cbfc294f37e44350cedc26b142e44609aa9fff56622bbe2d88"
    audit=summary["stream_audit"]
    expected_axioms=["Classical.choice","Quot.sound","propext"]
    root=audit["roots"][pins["target"]]
    if (set(audit["roots"])!={pins["target"]} or audit["sha256"]!=expected or audit["bytes"]!=61_614_167_571
            or root["kind"]!="thm" or type(root["value_id"]) is not int or type(root["type_id"]) is not int
            or audit["axiom_declarations"]!=expected_axioms or summary["provider_readback"]!={
                "target":pins["target"],"type_name":pins["type_name"],"axioms":expected_axioms}):
        raise ValueError("The theorem, its axiom audit or proof identity differs")
    pins_id=hashlib.sha256((directory/"replay/inputs.json").read_bytes()).hexdigest()
    if pins_id!="6d183ef262441472e9276562046a7c89691394d1b528a60afcc3fb17962d9fd8":
        raise ValueError("Pin manifest differs from the Iowa bootstrap")
    checkpoints={}
    for file in sorted((directory/"replay/checkpoints").glob("*.json")):
        data=file.read_bytes()
        if hashlib.sha256(data).hexdigest()!=summary["checkpoint_sha256"].get(file.stem):
            raise ValueError("Archived guest checkpoint digest differs for "+file.name)
        checkpoints[file.stem]=json.loads(data)["value"]
    projections={}
    for file in sorted((directory/"replay/projections").glob("leanchecker-reboot-*.json")):
        row=json.loads(file.read_bytes())
        if (row["source_sha256"]!=summary["checkpoint_sha256"].get(file.stem)
                or row["value"].get("distinct_boot_from_original") is not True or file.stem in checkpoints):
            raise ValueError("Restart projection lacks the identified original and changed boot")
        projections[file.stem]=row["value"]
    if "audited-stream" in checkpoints and checkpoints["audited-stream"]!=audit:
        raise ValueError("Published stream audit differs from the guest checkpoint")
    if "provider-readback" in checkpoints and checkpoints["provider-readback"]!=summary["provider_readback"]:
        raise ValueError("Published theorem readback differs from the guest checkpoint")
    accepted=set()
    raw_files=0
    for key,run in summary["checkers"].items():
        family="conron" if key in ("conron","conron-overlap","conron-source") else "lean"
        if key not in ("leanchecker","leanchecker-tuned","leanchecker-reboot","conron","conron-overlap","conron-source"):
            raise ValueError("Unknown implementation variant")
        original=checkpoints.get(key+"-verdict") or projections.get(key+"-verdict")
        if original and (original.get("exit")!=run.get("exit") or original.get("sha256")!=run.get("sha256")
                or original.get("verdict")!=run.get("verdict")):
            raise ValueError("Terminal checkpoint and public disposition disagree for "+key)
        for ext,channel in ((".log","stdout"),(".err","stderr")):
            p=directory/"replay"/(key+ext)
            if p.is_file():
                data=p.read_bytes()
                actual=hashlib.sha256(data).hexdigest()
                if actual!=run.get("retained_"+channel+"_sha256") or run.get(channel+"_sha256",actual)!=actual:
                    raise ValueError("Raw output digest differs for "+p.name)
                if run["status"]=="accepted" and ext==".log" and run["verdict"].encode() not in data.splitlines():
                    raise ValueError("Missing affirmative line in retained stdout")
                if run["status"]=="unsupported" and ext==".err" and (
                        b"reflexive member" not in data or run["diagnostic_member"].encode() not in data):
                    raise ValueError("Reported unsupported construct differs from the original diagnostic")
                raw_files+=1
        if run["status"]=="restart-censored":
            stop=run["restart_interruption"]
            if (key not in ("leanchecker","leanchecker-tuned") or stop["absent_unix"]<=stop["last_running_unix"]
                    or stop["binary_sha256"]!="2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"
                    or not all(summary["checkpoint_sha256"].get("stock-reboot-transition-"+k) for k in ("before","after"))):
                raise ValueError("Original stock interruption lacks the paired archived observations")
        if run["status"]=="deadline-censored":
            stop=run.get("operator_stop",{})
            if (run.get("exit")!=-15 or key not in ("leanchecker","leanchecker-tuned") or stop.get("label")!=key
                    or stop.get("signal")!="SIGTERM" or not summary["checkpoint_sha256"].get("operator-window-stop")
                    or run.get("verdict")=="Lean default kernel accepts the solution"):
                raise ValueError("Censored stock attempt lacks its identified operator signal and matching terminal exit")
        if run["status"]!="accepted":
            continue
        verdict=run.get("verdict","")
        if original and (original.get("accepted") is not True or original.get("sha256")!=expected
                or original.get("exit")!=0 or original.get("verdict")!=verdict):
            raise ValueError("Guest verdict checkpoint differs for "+key)
        if key in ("conron-source","leanchecker-tuned","leanchecker-reboot","conron-overlap"):
            first=checkpoints.get(key+"-started") or projections.get(key+"-started")
            if not original or not first or first.get("stream_sha256")!=expected:
                raise ValueError("Accepted auxiliary run lacks matching start and terminal guest records")
            if key=="conron-overlap" and original.get("audited_sha256")!=expected:
                raise ValueError("Independent concurrent proof digest differs")
            if key in ("conron-source","leanchecker-tuned","leanchecker-reboot") and (
                    original.get("stream_identity_stable") is not True or first.get("binary_sha256")!=original.get("binary_sha256")):
                raise ValueError("Auxiliary binary or stable-file identity differs")
            if key=="conron-source":
                build=run["source_build"]
                if (build.get("commit")!="3f22699b8fd370f97fa9a784f7df7c5decf8e100" or first.get("commit")!=build["commit"]
                        or build.get("tree")!="dba3e1c9ff11e7255b9f1b1295c6d850abdff342"
                        or build.get("cargo_lock_sha256")!="a19397f28ed3c9f03477d3923f0239ca7b33cc637627434ecaf4363c4473cfb9"
                        or build.get("binary_sha256")!=first["binary_sha256"]):
                    raise ValueError("Locked source build is inconsistent")
            if key in ("leanchecker-tuned","leanchecker-reboot") and first.get("binary_sha256")!="2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798":
                raise ValueError("Stock executable identity differs")
            if key=="leanchecker-reboot" and (first.get("input_rehashed") is not True or not run.get("distinct_boot_from_original")):
                raise ValueError("Restart input hash or changed boot was not established")
            if key in ("leanchecker-tuned","leanchecker-reboot") and (first.get("allocator_environment")!={"MIMALLOC_GENERIC_COLLECT":"1000000"}
                    or first.get("LEAN_NUM_THREADS")!="1"):
                raise ValueError("Tuned stock settings differ")
        if type(run.get("exit")) is not int or run["exit"]!=0 or run.get("sha256")!=expected:
            raise ValueError("Accepted status lacks a successful exit and original stream hash")
        if family=="conron":
            m=re.fullmatch(r"con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)",verdict)
            if not m or int(m[1])!=run.get("declarations"):
                raise ValueError("Independent checker evidence differs")
        elif verdict!="Lean default kernel accepts the solution":
            raise ValueError("Stock checker evidence differs")
        accepted.add(family)
    if summary["checker_families_both_accepted"]!=(accepted=={"lean","conron"}):
        raise ValueError("Independent family count differs")
    extra=summary.get("supplementary_nanoda")
    if extra:
        config=(directory/"replay/nanoda-strict-4.json").read_bytes()
        start=checkpoints.get("nanoda-supplement-started",{})
        if (hashlib.sha256(config).hexdigest()!="80849ba4e386fcfd3c7e65b405ef6a29efad88b90d0a3402f2ef6b5cd1429aff"
                or json.loads(config)!=start.get("config") or extra["config"]!=start["config"]
                or start.get("stream_sha256")!=expected or start.get("binary_sha256")!=extra["binary_sha256"]):
            raise ValueError("Supplementary input, binary or strict axiom configuration differs")
        for ext,channel in ((".log","stdout"),(".err","stderr")):
            p=directory/"replay"/("nanoda-supplement"+ext)
            if p.is_file():
                digest=hashlib.sha256(p.read_bytes()).hexdigest()
                if extra.get(channel+"_sha256")!=digest or extra.get("retained_"+channel+"_sha256")!=digest:
                    raise ValueError("Supplementary raw output differs")
                raw_files+=1
        end=checkpoints.get("nanoda-supplement-verdict") or checkpoints.get("nanoda-supplement-checker-exit")
        if extra.get("exit") is not None:
            if not end or any(end.get(k)!=extra.get(k) for k in ("exit","verdict","declarations","stdout_sha256","stderr_sha256")):
                raise ValueError("Supplementary terminal fields differ from the raw guest receipt")
            measured=end["measurement"]
            if (measured.get("stop_reason")!=extra.get("stop_reason") or measured["exit"]!=end["exit"]
                    or any(extra["measurement"].get(k)!=measured[k] for k in ("user_seconds","system_seconds","wall_seconds","max_rss_bytes","minimum_host_available_bytes"))):
                raise ValueError("Supplementary terminal resource measurements differ")
            if extra["status"]=="stopped" and (end.get("accepted") is True or not measured.get("stop_reason") or end.get("verdict") is not None):
                raise ValueError("Stopped supplementary replay has inconsistent verdict evidence")
        if extra["status"]=="accepted":
            end=checkpoints.get("nanoda-supplement-verdict",{})
            line="Checked "+str(extra["declarations"])+" declarations with no errors"
            if (type(end.get("exit")) is not int or end["exit"]!=0 or end.get("accepted") is not True
                    or end.get("stream_identity_stable") is not True or end.get("postcheck_digest_completed") is not True
                    or end.get("verdict")!=line or extra["verdict"]!=line or end.get("sha256")!=expected
                    or end.get("measurement",{}).get("stop_reason") is not None):
                raise ValueError("Supplementary acceptance differs from the named terminal checkpoint")
    proof=summary["proof_preservation"]
    if proof and (proof["uncompressed_sha256"]!=expected or proof["uncompressed_bytes"]!=audit["bytes"]
                  or not re.fullmatch("[0-9a-f]{64}",proof["compressed_sha256"]) or proof["compressed_bytes"]<=0):
        raise ValueError("Preservation and proof records differ")
    samples=summary["process_observations"]
    index=samples["observation_sha256"]
    if (len(index)!=samples["collections"] or index!=sorted(index)
            or hashlib.sha256(json.dumps(index,separators=(",",":")).encode()).hexdigest()!=samples["collection_sha256"]):
        raise ValueError("Process-observation index differs")
    life=summary.get("lifecycle")
    if life and (life["type"]!="compute.instances.deferredDelete" or life["initiator"]!="system" or life["status"]!="DONE"
                 or life["started_utc"]>life["finished_utc"] or set(life["inventories"])!={"instance","disk","snapshots"}
                 or any(v["matching_resources"]!=0 or v["observed_utc"][:19]<life["finished_utc"][:19]
                        or not re.fullmatch("[0-9a-f]{64}",v["evidence_sha256"]) for v in life["inventories"].values())):
        raise ValueError("Published operation or subsequent inventory chronology differs")
    profiler=summary.get("stock_cpu_profile")
    if profiler and (profiler["report_sha256"]!="1c0a694e4a8383becab17838d5160704f02eb6ed9fd97188d6e735e3774f4ea4"
                     or profiler["worker_map_source_sha256"]!="26d113c9f2915439e1c4ea5ec0f2506f8b816fe9b94c59e3f4495cb5b7da5d21"
                     or profiler["profile_metadata_sha256"]!="de5822e8767858bf12e2aa277072abad6a29575da92c9f86f615929793c0054c"
                     or profiler["expression_hash_lookup_by_checker"]!={"default":120,"tuned":11}
                     or profiler["samples"]!=378 or profiler["lost"]!=0):
        raise ValueError("CPU profile summary differs from the recorded joint sample")
    window=summary.get("final_stock_window")
    if window:
        rows=window["samples"]
        if len(rows)!=window["observations"] or rows[-1]["utc"]!=window["last_utc"]:
            raise ValueError("Final sampler window is inconsistent")
        for key,v in window["processes"].items():
            last=next(r for r in reversed(rows) if key in r["processes"])
            if last["utc"]!=v["last_active_utc"] or last["processes"][key]!=v["last_readable"]:
                raise ValueError("Final process summary differs from its sample series")
            if summary["checkers"][key]["status"]=="last-observed-active" and (v["files_at_last_active"]["verdict_file_present"] or summary["checkers"][key]["exit"] is not None):
                raise ValueError("Receiver censored a process with an available verdict or exit")
    controls=summary.get("resource_control_changes")
    if controls:
        snapshots=controls["samples"]
        stamps=[s["utc"] for s in snapshots]
        if stamps!=sorted(set(stamps)) or any(not re.fullmatch("[a-f0-9]{64}",s["sha256"]) for s in snapshots):
            raise ValueError("Control-group sample index differs")
        first=next((s for s in snapshots if s["sha256"]=="8319d53fdc1581a76e418f6760a88ba9ad58e773255e560681bab89503bfa89a"),None)
        if not first or first["utc"]!=controls["first_postchange_utc"]:
            raise ValueError("First changed-limits readback is absent")
        g=first["groups"]
        gib=1<<30
        if (g["default"]["memory.swap.max"]!=0 or g["tuned"]["memory.swap.max"]!=28*gib
                or [g["nanoda"][k] for k in ("memory.high","memory.max","memory.swap.max")]!=[50*gib,92*gib,20*gib]
                or [g[k]["memory.swap.current"] for k in ("default","tuned","nanoda")]!=[0,0,6856916992]):
            raise ValueError("Effective control-group settings or usage differ at the first readback")
    print(json.dumps({"theorem":pins["target"],"accepted_checker_families":sorted(accepted),
                      "supplementary_nanoda":extra["status"] if extra else None,
                      "guest_checkpoints_verified":len(checkpoints),"restart_projections_checked":len(projections),"raw_logs_verified":raw_files},indent=2))


if __name__=="__main__":
    verify(Path(__file__).resolve().parent.parent)
