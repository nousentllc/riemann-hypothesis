#!/usr/bin/env python3
"""Build the self-contained W09 continuation TeX and PDF from checked snapshots.

Default: reuse the adjacent frozen snapshots. --refresh: snapshot the parent
study's current results/methods/readbacks before building. No network or Git
mutation. This validates document data; it is not a proof checker.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
STEM = "FM06_W09_Explicit_Formula_2026-12-10"
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
REPO = "https://github.com/nousentllc/riemann-hypothesis"
CELLS = [
    ("16.11809565095832", "17.095055336743457", "430", "0.46"),
    ("17.095055336743457", "18.3639593609273", "484", "0.448"),
    ("18.3639593609273", "19.70783787010705", "558", "0.432"),
    ("19.70783787010705", "21.47053685576734", "643", "0.42000000000000004"),
    ("21.47053685576734", "23.473546180345075", "763", "0.398"),
    ("23.473546180345075", "26.021830899046545", "913", "0.34"),
    ("26.021830899046545", "29.160643441257857", "1122", "0.36600000000000005"),
    ("29.160643441257857", "32.98611183922858", "1409", "0.34400000000000003"),
    ("32.98611183922858", "37.50999337381991", "1803", "0.326"),
    ("37.50999337381991", "43.15858408894152", "2331", "0.31"),
    ("43.15858408894152", "50.05375811833818", "3086", "0.29200000000000004"),
    ("50.05375811833818", "58.04575811833818", "4151", "0.22"),
]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def save_json(name: str, data: object) -> None:
    (HERE / name).write_text(json.dumps(data, indent=2, ensure_ascii=True) + "\n")


def nfmt(value: int) -> str:
    return f"{value:,}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true")
    parser.add_argument("--tex-only", action="store_true")
    args = parser.parse_args()
    if args.refresh:
        sources = {
            STUDY / "report-work/results.json": "report_data.json",
            STUDY / "report-work/methods.md": "method_source.md",
            STUDY / "packet-staging/LOCAL-HOSTED-OBJECT-READBACK.json":
                "LOCAL-HOSTED-OBJECT-READBACK.json",
            STUDY / "packet-staging/LOCAL-DEVELOPMENT-MANIFEST.json":
                "LOCAL-DEVELOPMENT-MANIFEST.json",
            STUDY / "analytic-family/STATEMENT-REVIEW.md": "STATEMENT-REVIEW.md",
            STUDY / "analytic-family/STATEMENT-REVIEW.json": "STATEMENT-REVIEW.json",
            STUDY / "analytic-family/MIDDLE-INTERFACE-REVIEW.md":
                "MIDDLE-INTERFACE-REVIEW.md",
        }
        for source, name in sources.items():
            require(source.is_file(), f"Missing snapshot source: {source}")
            shutil.copyfile(source, HERE / name)
        save_json("INPUT-SNAPSHOT.json", {
            "scope": "Frozen report inputs; source readbacks and K/R are separately scoped.",
            "sources": [
                {"source": str(p.relative_to(STUDY)), "snapshot": n,
                 "bytes": (HERE / n).stat().st_size, "sha256": sha(HERE / n)}
                for p, n in sources.items()
            ],
        })
    data = json.loads((HERE / "report_data.json").read_text())
    core = data["core"]
    expanded = data["expanded_analytic"]
    glob = data["global"]
    custody = data["custody"]
    for role, record, count in [
        ("core", core, 11), ("expanded", expanded, 32), ("global", glob, 7)
    ]:
        require(record["status"] == "K_ACCEPTED", f"{role} lacks K acceptance")
        require(record["verdict"]["status"] == "PASS", f"{role} audit not PASS")
        roots = record["verdict"]["roots"]
        require(len(roots) == count, f"{role} root count mismatch")
        for name, axioms in roots.items():
            require(len(axioms) == 3 and set(axioms) == STANDARD_AXIOMS,
                    f"Unexpected axiom inventory: {name}")
    require(set(core["verdict"]["roots"]) <= set(expanded["verdict"]["roots"]),
            "Core roots must be included in expanded roots")
    require(len(expanded["verdict"]["objects"]) == 12, "Expected 12 modules")
    require("FM06.W09.NegativeShift.normalizedUnpairedNegativeShiftIdentity"
            in expanded["verdict"]["roots"], "Missing final normalized root")
    require(expanded["verification"]["status"] == "PASS"
            and expanded["verification"]["same_as_hosted_verdict"]
            and expanded["verification"]["manifest_entries"] == 80,
            "Expanded custody/auditor readback mismatch")
    require(set(glob["verdict"]["remaining_premises"]) == {
        "FM06.W09.Global.MiddlePremises",
        "Erdos985.DirichletLNonvanishingRightOfHalf",
    }, "Unexpected global remaining premise inventory")
    require(len(glob["verdict"]["new_global_roots"]) == 4,
            "Expected four global conclusions")
    require(glob["process_verdict"]["status"] == "PASS"
            and glob["cleanup_status"] == "PASS", "Global process not accepted")
    require(data["open_middle_cells"] == 12, "Middle field status changed")
    require(data["new_independent_replay"] == "NOT_RUN", "Replay status changed")
    require(custody["status"] == "PASS" and custody["archives"] == 6
            and custody["archive_bytes"] == 110243721
            and custody["git_files_verified"] == 114
            and custody["custody_manifest_entries_verified"] == 113,
            "Unexpected final custody inventory")
    readback = json.loads((HERE / "LOCAL-HOSTED-OBJECT-READBACK.json").read_text())
    require(readback["status"] == "PASS" and len(readback["modules"]) == 12,
            "Expected twelve object reproductions")
    for item in readback["modules"]:
        obj = expanded["verdict"]["objects"][item["module"]]
        require(item["same_bytes"] and item["source_sha256"] == obj["source_sha256"]
                and item["hosted_object_sha256"] == item["local_object_sha256"]
                == obj["olean_sha256"] and item["bytes"] == obj["olean_bytes"],
                f"Object reproduction mismatch: {item['module']}")
    dev = json.loads((HERE / "LOCAL-DEVELOPMENT-MANIFEST.json").read_text())
    require((dev["attempts"], dev["successes"], dev["failed"], dev["zip_bytes"])
            == (15, 12, 3, 67742), "Development history changed")
    for row in expanded["resource_rows"]:
        require(row["compiler_exit"] == 0, f"Failed resource row: {row['module']}")

    core_art = core["artifact"]
    exp_art = expanded["artifact"]
    global_verdict = glob["verdict"]
    prop = glob["process_verdict"]["properties"]
    custody_commit = custody["custody_commit"]
    custody_url = (f"{REPO}/tree/{custody_commit}/research/uriel/experiments/"
                   "fm06-dirichlet-grh/reports/technical/"
                   "W09-Explicit-Formula-2026-12-10/evidence")
    replacements = {
        "SNAPSHOT": "10 December 2026",
        "PUBLICATION_STATUS": "Terminal scientific and custody evidence verified.",
        "EXPANDED_TABLE_STATUS": r"\status{pass}{K PASS}",
        "EXPANDED_TABLE_SCOPE": (
            "Twelve modules; 32 readbacks, including the negative derivatives "
            "and exact normalized unpaired formula."),
        "CUSTODY_TABLE_STATUS": r"\status{pass}{I PASS}",
        "CUSTODY_TABLE_SCOPE": (
            "Six exact archives; 110,243,721 bytes; 114 Git blob identities "
            "and 113 custody checksums verified."),
        "EXPANDED_SECTION_STATUS": (
            r"\textbf{\color{pass}Accepted in the expanded 32-root gate.} "
            "All twelve modules compiled; each named readback has exactly "
            r"the three standard axioms. The final statement includes both "
            r"powered-family summability conclusions. \refe{2}"),
        "GLOBAL_WALL": global_verdict["wall_time"],
        "GLOBAL_RSS_KIB": nfmt(global_verdict["peak_rss_kib"]),
        "GLOBAL_RSS_GIB": f"{global_verdict['peak_rss_kib'] / 1048576:.2f}",
        "CGROUP_MEMORY_GIB": f"{int(prop['MemoryPeak']) / 2**30:.3f}",
        "CGROUP_SWAP_GIB": f"{int(prop['MemorySwapPeak']) / 2**30:.2f}",
        "GLOBAL_FAULTS": nfmt(global_verdict["major_page_faults"]),
        "GLOBAL_OLEAN_BYTES": nfmt(global_verdict["olean_bytes"]),
        "ANALYTIC_RESOURCE_ROWS": "\n".join(
            rf"\texttt{{{row['module'].removeprefix('W09')}}} & "
            f"{row['elapsed_seconds']:.2f} & {row['max_rss_kib'] / 1048576:.3f}"
            + r"\\"
            for row in expanded["resource_rows"]
        ),
        "CELL_ROWS": "\n".join(
            f"{i} & " + " & ".join(values) + r"\\"
            for i, values in enumerate(CELLS, 1)
        ),
        "CUSTODY_PARAGRAPH": (
            r"\textbf{\color{pass}Custody verified in Git.} "
            f"Workflow {custody['workflow_run']} completed successfully. "
            r"The six-archive record is pinned at commit "
            rf"\code{{{custody_commit}}}. "
            "Its 110,243,721 archive bytes match the downloaded producer ZIPs; "
            "all 114 stored Git blob IDs and sizes and all 113 custody "
            r"checksums were read back and verified. \refe{11}"),
        "CORE_ARTIFACT": str(core_art["id"]),
        "CORE_ARTIFACT_BYTES": nfmt(core_art["size_in_bytes"]),
        "EXPANDED_ARCHIVE_ROW": (
            f"Accepted expanded analytic gate & {exp_art['id']} & "
            f"{nfmt(exp_art['size_in_bytes'])}" + r"\\"),
        "CORE_SHA": core_art["digest"].removeprefix("sha256:"),
        "EXPANDED_SHA": exp_art["digest"].removeprefix("sha256:"),
        "GLOBAL_SHA": glob["artifact_sha256"],
        "GLOBAL_OLEAN_SHA": global_verdict["olean_sha256"],
        "CORE_RUN": str(core["run"]),
        "CORE_SOURCE": core["source_commit"],
        "EXPANDED_REFERENCE": (
            rf"\href{{{REPO}/actions/runs/{expanded['run']}}}"
            rf"{{Run {expanded['run']}}}; source "
            rf"\code{{{expanded['source_commit']}}}. Twelve modules and 32 "
            "roots; 80 manifest entries. The actual receipt auditor was rerun "
            "with an identical verdict. Local and hosted final object hashes "
            "also agree for all twelve modules."),
        "GLOBAL_RUN": str(glob["run"]),
        "GLOBAL_SOURCE": glob["source_commit"],
        "CUSTODY_REFERENCE": (
            rf"\href{{{REPO}/actions/runs/{custody['workflow_run']}}}"
            rf"{{Run {custody['workflow_run']}}}; "
            rf"\href{{{custody_url}}}{{exact archive and selected-receipt directory}}. "
            rf"Commit \code{{{custody_commit}}}; six archives, "
            "110,243,721 bytes. Custody does not change K or R scope."),
        "EXPANDED_SOURCE": expanded["source_commit"],
    }
    template_path = HERE / "report_template.tex"
    template = template_path.read_text()
    tokens = set(re.findall(r"@@([A-Z0-9_]+)@@", template))
    require(tokens == set(replacements),
            f"Placeholder mismatch: missing={tokens - set(replacements)}, "
            f"unused={set(replacements) - tokens}")
    tex = template
    for token, value in replacements.items():
        tex = tex.replace(f"@@{token}@@", value)
    require(not re.search(r"@@[A-Z0-9_]+@@", tex), "Unresolved placeholder")
    output = HERE / f"{STEM}.tex"
    output.write_text(tex)
    save_json("EXACT-MIDDLE-CELLS.json", {
        "source": "Pinned exact CSV and accepted W09GlobalEnvelope interface",
        "csv_source_commit": "b915a5bdef1d00e1379867323b5aa511c550226c",
        "csv_sha256": "874b12a740fbb773b646bf2009d233d8540f62e3b6fcb98647adbc7fbb5ee329",
        "cells": [
            dict(cell=i, lower=v[0], upper=v[1], cutoff=int(v[2]), smoothing=v[3],
                 status="OPEN")
            for i, v in enumerate(CELLS, 1)
        ],
        "note": "Strings preserve exact input rationals; this is no exclusion proof.",
    })
    build = {
        "status": "DATA_VALIDATED",
        "scope": "Document generation and data consistency; not Lean acceptance",
        "input_snapshot_sha256": sha(HERE / "INPUT-SNAPSHOT.json"),
        "report_data_sha256": sha(HERE / "report_data.json"),
        "template_sha256": sha(template_path),
        "tex_sha256": sha(output),
        "validated_root_counts": {"core": 11, "expanded": 32, "global": 7},
        "expanded_modules": 12,
        "local_hosted_identical_objects": 12,
        "new_R": "NOT_RUN",
        "open_middle_cells": 12,
        "custody_commit": custody_commit,
    }
    if not args.tex_only:
        env = os.environ.copy()
        format_probe = subprocess.run(["kpsewhich", "pdflatex.fmt"],
                                      capture_output=True, text=True)
        if not format_probe.stdout.strip():
            # This runtime ships TeX source packages without generated formats
            # or filename caches. Build a private format without changing the
            # system installation; normal TeX installations skip this branch.
            runtime = HERE / "tex-runtime"
            runtime.mkdir(exist_ok=True)
            env["TEXMF"] = "{/usr/share/texlive/texmf-dist,/usr/share/texmf,/etc/texmf}"
            env["TEXFORMATS"] = str(runtime) + ":"
            env["TEXFONTMAPS"] = str(runtime) + ":"
            maps = [
                Path("/usr/share/texmf/fonts/map/dvips/lm/lm.map"),
                Path("/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/cm.map"),
                Path("/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/cmextra.map"),
                Path("/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts/symbols.map"),
            ]
            (runtime / "pdftex.map").write_text(
                "\n".join(p.read_text() for p in maps))
            if not (runtime / "pdflatex.fmt").is_file():
                init = subprocess.run(
                    ["pdftex", "-ini", "-interaction=nonstopmode",
                     "-halt-on-error", "-jobname=pdflatex", "-progname=pdflatex",
                     "-etex", "pdflatex.ini"],
                    cwd=runtime, env=env, capture_output=True, text=True)
                (runtime / "format-generation.txt").write_text(init.stdout + init.stderr)
                require(init.returncode == 0, "Private pdfLaTeX format build failed")
        cmd = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", output.name]
        for pass_no in (1, 2):
            completed = subprocess.run(cmd, cwd=HERE, env=env,
                                       capture_output=True, text=True)
            (HERE / f"latex-pass-{pass_no}.txt").write_text(
                completed.stdout + completed.stderr)
            require(completed.returncode == 0,
                    f"LaTeX pass {pass_no} failed; inspect latex-pass-{pass_no}.txt")
        log = (HERE / f"{STEM}.log").read_text(errors="replace")
        build["overfull_boxes"] = re.findall(r"Overfull [^\n]+", log)
        build["missing_characters"] = re.findall(r"Missing character[^\n]+", log)
        build["latex_warnings"] = re.findall(r"LaTeX Warning:[^\n]+", log)
        pdf = HERE / f"{STEM}.pdf"
        build["pdf_bytes"] = pdf.stat().st_size
        build["pdf_sha256"] = sha(pdf)
        build["status"] = "BUILT_PENDING_VISUAL_REVIEW"
    save_json("BUILD-VALIDATION.json", build)
    print(json.dumps(build, indent=2))


if __name__ == "__main__":
    main()
