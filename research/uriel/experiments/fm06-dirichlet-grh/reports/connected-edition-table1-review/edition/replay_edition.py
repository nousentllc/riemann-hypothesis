"""Repeat the compact evidence checks for the Conditional Replay and Provider Trace Edition."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "manuscript/evidence"
DATA = EVIDENCE / "provider-trace-edition"


def read(path):
    return json.loads(path.read_text())


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(script):
    return subprocess.check_output([sys.executable, "-B", str(script)])


def check_proofs(solution_file=None, challenge_file=None):
    conditional = DATA / "conditional-challenge-final"
    stock = read(conditional / "conditional-comparator.json")
    ron = read(conditional / "conditional-conron.json")
    first = read(conditional / "conditional-stage.json")
    config = read(conditional / "ConditionalChallenge.json")
    solution = stock["solution_sha256"]
    challenge = stock["challenge_sha256"]
    require(stock["accepted"] and ron["accepted"] and stock["exit"] == ron["exit"] == 0, "Conditional verdicts")
    require(first["accepted"] is None and first["exit"] is None, "Interim status")
    require(first["solution_sha256"] == ron["input_sha256"] == ron["post_sha256"] == solution, "Solution digests")
    require(first["challenge_sha256"] == challenge and stock["solution_bytes"] == ron["bytes"] == 1010031522, "Challenge identity")
    require(ron["command"] == ["con-ron", "--verified", "ConditionalSolution.ndjson"], "Proof-only invocation")
    require("--inadvisably-no-sandbox" in stock["command"] and "--challenge-from-export" in stock["command"], "Comparator invocation")
    require(set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, "Axiom configuration")
    require(config["theorem_names"] == ["FM06.FinalFinite.bach", "FM06.FinalFinite.miller"], "Conditional roots")
    require((conditional / "conditional-comparator.log").read_text().splitlines()[-2:] ==
            ["Lean default kernel accepts the solution", "Your solution is okay!"], "Terminal comparator output")
    for extension in ("stdout", "stderr"):
        require(sha(conditional / ("conditional-conron." + extension)) == ron[extension + "_sha256"], extension)
    require(ron["declarations"] == 347894 and "accepted 347894 declarations" in
            (conditional / "conditional-conron.stdout").read_text(), "Verified declaration count")
    if solution_file:
        for file, digest, size in [(solution_file, solution, 1010031522), (challenge_file, challenge, 356424844)]:
            require(file.stat().st_size == size and sha(file) == digest, str(file))

    earlier = DATA / "earlier-conditional"
    first_export = read(earlier / "result.json")
    require(first_export["bytes"] == 1010030680 and first_export["sha256"] != solution and
            first_export["declarations"] == 347891, "Earlier conditional export")
    for name in ["leanchecker", "conron"]:
        receipt = read(earlier / (name + ".json"))
        require(receipt["stream_sha256"] == first_export["sha256"] and receipt["exit"] == 0, name)
    provider = read(EVIDENCE / "historical/Iowa-evidence.json")["checkers"]["conron-source"]
    require(provider["exit"] == 0 and provider["declarations"] == 1483048, "Full provider")
    pair = DATA / "discharged-pair"
    compare = read(pair / "cloud-exact-verdict.json")
    proof = read(pair / "pure-conron-verdict.json")
    stopped = read(pair / "pure-stock-verdict.json")
    empty = read(DATA / "empty-suffix-recovery.json")
    appended = read(DATA / "linked-candidate/closed-stream.json")
    require(compare["accepted"] and compare["declarations"] == [["15997", "2", "1758793"]] and
            compare["justified"] == ["FM06.ProviderReplay.bach", "FM06.ProviderReplay.miller"], "Discharged compare")
    require(proof["accepted"] and proof["declarations"] == 1758793 and not stopped["accepted"] and
            stopped["exit"] == -15, "Discharged pair dispositions")
    require(compare["post_solution_sha256"] == proof["postcheck_sha256"] == stopped["postcheck_sha256"] ==
            empty["sha256"] == empty["base_sha256"] == appended["base_sha256"], "Recovered base")
    require(empty["suffix_bytes"] == 0 and empty["suffix_sha256"] == hashlib.sha256(b"").hexdigest()
            and empty["bytes"] == 62113469673, "Empty control")
    require(appended["suffix_bytes"] == 5595949 and appended["bytes"] == empty["bytes"] + appended["suffix_bytes"],
            "Linked candidate size")
    for which in ["full-stock", "full-conron"]:
        receipt = read(DATA / "linked-candidate" / which / "result.json")
        require(not receipt["accepted"] and not receipt["whole_input_delivered"] and
                receipt["expected_sha256"] == appended["sha256"], which)
    return {"direct_conditional_sha256": first_export["sha256"], "conditional_solution_sha256": solution,
            "conditional_challenge_sha256": challenge, "conditional_exports_rehashed": bool(solution_file),
            "provider_sha256": provider["sha256"], "discharged_pair_sha256": empty["sha256"],
            "linked_candidate_sha256": appended["sha256"]}


def check_trace():
    with tempfile.TemporaryDirectory() as folder:
        target = Path(folder)
        with zipfile.ZipFile(next(DATA.glob("*Expanded-Reproducibility.zip"))) as archive:
            for member in archive.namelist():
                require(not Path(member).is_absolute() and ".." not in Path(member).parts, member)
            archive.extractall(target)
        for line in (target / "SHA256SUMS").read_text().splitlines():
            digest, name = line.split("  ", 1)
            require(sha(target / name) == digest, name)
        capture = target / "data"
        output = run(capture / "replay_public.py").decode().strip()
        with (capture / "samples.csv").open() as stream:
            samples = list(csv.DictReader(stream))
        require(len(samples) == 4645 and all(int(r["major_faults"]) == int(r["swap_bytes"]) == 0 for r in samples),
                "Sampled major faults and swap")
        op = read(capture / "declaration-result.json")
        fits = read(capture / "phase-fits.json")["fits"]
        require(op["declaration"] == "GlobalTheory.CompanionTheory.SegFine2.not_isSubquotient_dec" and
                op["window_samples"] == 798 and op["exit"]["returncode"] == -15, "Operation and stop")
        require(all(op["first"]["cpu"] < f["switch_cpu"] < op["last"]["cpu"] for f in fits) and
                fits[0]["ramp_cpu"] < op["first"]["cpu"], "Two fitted transitions")
        require(sha(target / "figures/two-observers.png") ==
                sha(ROOT / "connected-edition-closed-primality/figures/two-observers.png"), "Published plot")
        return output


def check_finite():
    lifts = DATA / "witness-lifting"
    require(run(lifts / "check_lifts.py") == (lifts / "results.json").read_bytes(), "Bounded lifts")
    with zipfile.ZipFile(EVIDENCE / "bach-companions/bach-inputs.zip") as archive:
        table = archive.read("bach-notes/data/G_upto_10000000.u8")
    require(len(table) == 10000001 and hashlib.sha256(table).hexdigest() ==
            "112ba04db001786c759d3ee06f1b0dbd287de02fc896408557d0fba0ac4c2fa7", "Threshold table")
    with zipfile.ZipFile(DATA / "subgroup-record-history/one-million-sweep.zip") as archive:
        with archive.open("all.csv") as stream:
            count = 0
            for n, row in enumerate(csv.DictReader(io.TextIOWrapper(stream)), 3):
                require(int(row["n"]) == n and int(row["G"]) == table[n], f"Threshold at {n}")
                count += 1
    require(count == 999998, "Finite coverage")
    return {"moduli_tested_for_lifts": [119, 1202759], "matched_historical_thresholds": count}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solution", type=Path)
    parser.add_argument("--challenge", type=Path)
    args = parser.parse_args()
    if bool(args.solution) != bool(args.challenge):
        parser.error("Supply both export paths together.")
    print(json.dumps({"proofs": check_proofs(args.solution, args.challenge), "finite": check_finite(),
                      "provider_trace": check_trace()}, indent=2))


if __name__ == "__main__":
    main()
