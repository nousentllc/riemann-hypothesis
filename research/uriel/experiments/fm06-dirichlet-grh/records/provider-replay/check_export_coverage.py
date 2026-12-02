"""Measure syntax, kernel acceptance and requested-root coverage on three small proof streams."""
import argparse
import json
import os
from pathlib import Path
import shutil

from provider_restore import load, sha, write
from replay_branches import inspect_roots, measured


MODULE = "ExportCoverageControl"
ROOTS = ["FM06.ExportCoverageControl.retain", "FM06.ExportCoverageControl.retainLeft"]


def run(bins, toolchain, output):
    binary_hashes = {name: sha(bins / name) for name in ("lean", "leanexport", "leanchecker", "con-ron")}
    if binary_hashes != load(toolchain)["sha256"]:
        raise ValueError("Tool binaries differ from the recorded toolchain")
    output.mkdir(parents=True, exist_ok=False)
    source = output / (MODULE + ".lean")
    shutil.copyfile(Path(__file__).with_name(source.name), source)
    environment = dict(os.environ, LEAN_PATH=str(output))
    compile_job = measured("compile", [bins / "lean", "-j1", "-o", MODULE + ".olean", source.name],
                           output, environment, output)
    full = output / "complete.ndjson"
    command = [bins / "leanexport", MODULE, "--", *ROOTS]
    export = measured("export", command, output, environment, output, full)
    complete = inspect_roots(full, export, set())
    first = complete["roots"][ROOTS[0]]
    lines = full.read_bytes().splitlines(keepends=True)
    end = next(i + 1 for i, line in enumerate(lines)
               if (row := json.loads(line).get("thm")) and
               (row["type"], row["value"]) == (first["type_id"], first["value_id"]))
    if not 0 < end < len(lines) or "thm" not in json.loads(lines[-1]):
        raise ValueError("Unexpected two-root export layout")
    prefix = output / "one-complete-root.ndjson"
    prefix.write_bytes(b"".join(lines[:end]))
    malformed = output / "incomplete-final-record.ndjson"
    malformed.write_bytes(b"".join(lines[:-1]) + lines[-1][:-5])
    cases = {}
    for stream in (full, prefix, malformed):
        record = dict(command=export["command"], stream_bytes=stream.stat().st_size, stream_sha256=sha(stream))
        try:
            inspect_roots(stream, record, set())
            coverage = "both requested proof bodies present"
        except json.JSONDecodeError:
            coverage = "malformed JSON declaration"
        except AssertionError as error:
            if error.args != ([ROOTS[1]],):
                raise
            coverage = "second requested proof body absent"
        verdicts = {}
        for label, args in (("leanchecker", ["--from-export"]), ("con-ron", ["--verified", "--jobs=1"])):
            log = stream.stem + "-" + label
            step = measured(log, [bins / label, *args, stream.name], output, environment, output, check=False)
            message = (output / (log + ".log")).read_text()
            accepted = (("Lean default kernel accepts the solution" in message) if label == "leanchecker"
                        else ("con-ron: accepted" in message and "(--verified)" in message))
            verdicts[label] = {"exit": step["exit"], "acceptance_message_and_exit_zero": step["exit"] == 0 and accepted}
        cases[stream.name] = dict(bytes=record["stream_bytes"], sha256=record["stream_sha256"],
                                  requested_root_coverage=coverage, checkers=verdicts)
    assert cases[full.name]["requested_root_coverage"] == "both requested proof bodies present"
    assert cases[prefix.name]["requested_root_coverage"] == "second requested proof body absent"
    assert cases[malformed.name]["requested_root_coverage"] == "malformed JSON declaration"
    assert all(v["acceptance_message_and_exit_zero"] for v in cases[full.name]["checkers"].values())
    summary = dict(source_sha256=sha(source), compile_exit=compile_job["exit"], tool_sha256=binary_hashes,
                   requested_roots=ROOTS, cases=cases)
    write(output / "result.json", summary)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bin", "toolchain", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.bin.resolve(), args.toolchain.resolve(), args.out.resolve()), indent=2))
