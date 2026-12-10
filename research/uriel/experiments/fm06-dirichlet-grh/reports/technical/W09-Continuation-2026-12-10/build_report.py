#!/usr/bin/env python3
"""Build one synchronized TeX/PDF/Markdown continuation checkpoint."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from zoneinfo import ZoneInfo

HERE = Path(__file__).resolve().parent
STEM = "FM06_W09_Continuation_2026-12-10"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tex(value):
    mapping = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}
    return "".join(mapping.get(char, char) for char in str(value))


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def validate(data):
    verified = {}
    for key, study in data["studies"].items():
        require(study["status"] in {"PASS", "PENDING", "FAIL", "INCOMPLETE", "CANCELLED", "NOT_ACCEPTED"}, "unknown status " + key)
        if study["status"] != "PASS":
            if key == "grh_composition" and study["status"] == "NOT_ACCEPTED":
                path = HERE / study["receipt_path"]
                terminal = json.loads(path.read_text())
                require(terminal["status"] == "NOT_ACCEPTED"
                        and terminal["run_id"] == study["run_id"]
                        and terminal["source_commit"] == study["source_commit"]
                        and terminal["global_roots_accepted"] is False
                        and terminal["global_root_verdict"] is None,
                        "unaccepted GRH run must remain unaccepted")
                verified[key] = {"path": str(path), "sha256": digest(path), "scope": "terminal operational metadata; no Lean acceptance"}
            continue
        path = study.get("receipt_path")
        if path is None:
            require(study["kind"] == "E" and study.get("evidence_verified_by_parent") is True,
                    "PASS requires a terminal receipt: " + key)
            verified[key] = {"method": "parent-verified engineering receipt", "artifact_sha256": study["artifact_sha256"]}
            continue
        path = (HERE / path).resolve()
        require(path.is_file(), "missing receipt " + str(path))
        if key == "small_replay":
            receipt = dict(line.split("=", 1) for line in path.read_text().splitlines() if "=" in line)
            require(receipt.get("status") == "PASS" and receipt.get("stock_exit") == "0"
                    and receipt.get("source_built_con_ron_exit") == "0" and receipt.get("roots") == "2"
                    and receipt.get("finite_10M_replay") == "not_attempted", "bounded replay acceptance")
            roots = (path.parent / "roots.txt").read_text().splitlines()
            require(roots == study["expected_roots"], "replay root scope")
            inventory = json.loads((path.parent / "export-inventory.json").read_text())
            require(set(inventory["roots"]) == set(roots)
                    and all(root["kind"] == "thm" for root in inventory["roots"].values()), "actual theorem proof values")
            require(inventory["sha256"] == data["proof_streams"]["small"]["sha256"], "replay proof identity")
        else:
            receipt = json.loads(path.read_text())
            require(receipt.get("status") == "PASS", "receipt not PASS: " + key)
            expected = study.get("expected_roots", [])
            if expected:
                roots = receipt.get("roots", {})
                require(set(expected) <= set(roots), "missing accepted roots: " + key)
                require(all(set(roots[name]) <= ALLOWED for name in expected), "unexpected root axioms: " + key)
            if key in {"full_composition", "grh_composition"}:
                require(receipt.get("remaining_premises") == study["remaining_premises"],
                        "remaining premise scope mismatch: " + key)
        verified[key] = {"path": str(path), "sha256": digest(path)}
    probe = data.get("million_probe")
    if probe is not None:
        path = (HERE / probe["receipt_path"]).resolve()
        resource_path = (HERE / probe["resource_path"]).resolve()
        receipt = json.loads(path.read_text())
        resource = json.loads(resource_path.read_text())
        require(probe["status"] == receipt["status"] == "INCOMPLETE", "million probe scope/status")
        require(receipt["exit_code"] == probe["exit_code"] == 124, "million probe timeout")
        require(receipt["terminal_acceptance_lines"] == 0
                and receipt["stock_checker_executed"] is False
                and receipt["dual_replay_acceptance"] is False
                and receipt["ten_million_replay_acceptance"] is False, "million probe must not imply R")
        require(receipt["stream_sha256_before"] == receipt["stream_sha256_after"]
                == data["proof_streams"]["million"]["sha256"], "million probe proof identity")
        require(receipt["checker_sha256"] == probe["checker_sha256"], "million probe checker identity")
        require(resource["max_rss_kib"] == probe["peak_rss_kib"], "million probe resources")
        verified["million_probe"] = {"path": str(path), "sha256": digest(path),
                                     "resource_path": str(resource_path), "resource_sha256": digest(resource_path)}
    for custody_key in ("connections_custody", "grh_custody"):
        connections = data.get(custody_key)
        if connections is None:
            continue
        path = HERE / connections["receipt_path"]
        receipt = json.loads(path.read_text())
        require(receipt["status"] == connections["status"] == "PASS", "connections custody status")
        require(receipt["commit"] == connections["source_commit"], "connections custody commit")
        require(len(receipt["archives"]) == connections["archives"]
                and sum(entry["bytes"] for entry in receipt["archives"]) == connections["zip_bytes"],
                "connections custody archive inventory")
        verified[custody_key] = {"path": str(path), "sha256": digest(path)}
    appendix = data.get("source_appendix")
    if appendix is not None:
        path = HERE / appendix["path"]
        require(digest(path) == appendix["sha256"], "source appendix identity")
        verified["source_appendix"] = {"path": str(path), "sha256": digest(path), "scope": appendix["scope"]}
    return verified


def color(status):
    return "pass" if status == "PASS" else "pending" if status == "PENDING" else "fail"


def status_tex(study, table=False):
    if table and study["status"] == "NOT_ACCEPTED":
        return r"\status{fail}{\small\mbox{NOT}\newline\mbox{ACCEPTED}}"
    return "\\status{" + color(study["status"]) + "}{" + tex(study["status"].replace("_", " ")) + "}"


def state_text(study, passed, pending):
    if study["status"] == "PASS":
        return passed
    if study["status"] == "PENDING":
        return pending
    return "The recorded gate is " + tex(study["status"].replace("_", " ")) + ". " + tex(study["note"]) + " No acceptance is inferred from that outcome."


def evidence_entry(number, study, repository):
    run = study.get("run_id")
    run_link = (r"\href{https://github.com/" + repository + "/actions/runs/" + str(run) + "}{Run " + str(run) + "}") if run else "No terminal run recorded"
    lines = [r"\hypertarget{e" + str(number) + "}{}\\textbf{E" + str(number) + ". " + tex(study["label"]) + ".} " + run_link + "; " + status_tex(study) + ".\\par"]
    if study.get("source_commit"):
        commit = study["source_commit"]
        lines.append(r"{\scriptsize Source \href{https://github.com/" + repository + "/commit/" + commit + "}{\\nolinkurl{" + commit + "}}" + ("; artifact " + str(study["artifact_id"]) if study.get("artifact_id") else "") + ".}\\par")
    if study.get("artifact_sha256"):
        lines.append(r"\hash{" + study["artifact_sha256"] + "}\\par")
    return "\n".join(lines)


def render(data, verified):
    studies = data["studies"]
    full, lls, budget, replay = (studies[key] for key in ("full_composition", "lls_bridge", "conductor_budget", "small_replay"))
    join = studies["grh_composition"]
    when = datetime.fromisoformat(data["snapshot_utc"].replace("Z", "+00:00"))
    eastern = when.astimezone(ZoneInfo("America/Detroit"))
    snapshot = eastern.strftime("%d %B %Y, %I:%M:%S %p EST") + " (" + when.strftime("%H:%M:%S UTC") + ")"
    composition_exec = state_text(full,
        r"\textbf{The actual finite-plus-tail composition has now passed.} Its four new global roots use the accepted finite theorem in the same Lean environment and retain only \code{MiddlePremises} and \code{LLSOutside} as explicit analytic premises. \refe{4}",
        r"\textbf{The actual finite-plus-tail composition is still pending at this snapshot.} The lightweight conditional assembly is accepted; the new four-root study must still supply its terminal verdict before the actual two-premise composition is accepted. \refe{4}")
    if join["status"] == "PASS":
        composition_exec = (r"\textbf{The actual global GRH specialization has passed.} Its four global roots combine the accepted finite theorem, arithmetic tail, and precise LLS adapter. Only \code{MiddlePremises} and the explicit \code{DirichletLNonvanishingRightOfHalf} hypothesis remain. \refe{15}")
    composition_detail = state_text(full,
        r"\textbf{Accepted actual composition.} The new module imports \code{W14WaveBFinite} and \code{W09SharpAssembly}. Its four roots are \code{globalSharp}, \code{globalSharpEquality}, \code{globalStrict}, and \code{weakUniversalIffCoefficient} in \code{FM06.WaveB.FullComposition}. The resulting global theorem requires \code{MiddlePremises} and \code{LLSOutside}, while finite and arithmetic-tail evidence are actual imported proofs. \refe{4}",
        r"\textbf{New composition gate: pending.} The proposed module imports \code{W14WaveBFinite} and \code{W09SharpAssembly}. It is designed to produce four roots in \code{FM06.WaveB.FullComposition}: \code{globalSharp}, \code{globalSharpEquality}, \code{globalStrict}, and \code{weakUniversalIffCoefficient}. Until terminal acceptance, these remain source-level composition targets. \refe{4}")
    full_resources = "The new global process has no accepted terminal resource record in this snapshot."
    if full["status"] == "PASS":
        receipt = json.loads((HERE / full["receipt_path"]).resolve().read_text())
        if all(key in receipt for key in ("wall_time", "peak_rss_kib")):
            full_resources = "The newly accepted global composition took \\textbf{" + tex(receipt["wall_time"]) + "} and recorded \\textbf{" + f"{receipt['peak_rss_kib']:,}" + " KiB} peak RSS. User/system CPU was 25.02/84.89 seconds (22\\% CPU), with 1,443,174 major page faults. These measurements cover the whole import-and-compile process; they do not isolate theorem elaboration. \\refe{4}"
        else:
            full_resources = "The global gate is accepted; the source receipt supplies its terminal evidence. Resource details should be read from its retained per-process log. \\refe{4}"
    lls_text = state_text(lls,
        r"The bridge \code{llsOutsideOfGRH} is now accepted: it derives the exact \code{LLSOutside} proposition from that explicit nonvanishing hypothesis. It does not discharge the hypothesis and imports no provider proving it. The actual global specialization has a separate terminal gate, recorded in the composition section. \refe{7}\refe{15}",
        r"The GRH-to-LLS adapter remains a source candidate at this snapshot. Exact recovery of the earlier LLS package is accepted, but source recovery is not compilation or compatibility acceptance. The forthcoming bridge must compile the precise implication above. \refe{6}\refe{7}")
    budget_text = state_text(budget,
        r"The three conductor arithmetic roots are accepted: \code{conductorLogBudget}, \code{conductorSaving}, and \code{obstructionCostLogBudget} in \code{FM06.W09.MiddleArithmetic}. They formalize the additive budget, its nonnegative weighted form, and its obstruction-cost specialization. \refe{8}",
        r"Three corresponding arithmetic roots are prepared but not yet accepted: \code{conductorLogBudget}, \code{conductorSaving}, and \code{obstructionCostLogBudget}. Their status is independent of source recovery and the LLS bridge. \refe{8}")
    join_detail = state_text(join,
        r"\textbf{The actual GRH specialization is accepted.} Four roots in \code{FM06.WaveB.GRHComposition} compose the accepted finite theorem, arithmetic tail, and precise LLS adapter. The only remaining proposition arguments are \code{FM06.W09.Global.MiddlePremises} and \code{Erdos985.DirichletLNonvanishingRightOfHalf}. This is K acceptance; it adds no independent replay or proof of GRH. \refe{15}",
        r"\textbf{Actual GRH specialization: pending.} The join targets four roots in \code{FM06.WaveB.GRHComposition}, with \code{MiddlePremises} and \code{Erdos985.DirichletLNonvanishingRightOfHalf} as the exact remaining arguments. The LLS adapter is accepted separately; the joined global module still requires its own terminal receipt. \refe{15}")
    if join["status"] == "PASS":
        receipt = json.loads((HERE / join["receipt_path"]).read_text())
        join_detail += " Fresh join: \\textbf{" + tex(receipt["wall_time"]) + "}, \\textbf{" + f"{receipt['peak_rss_kib']:,}" + " KiB} peak RSS."
    elif join["status"] == "NOT_ACCEPTED":
        join_detail = (r"\textbf{The actual GRH specialization is not accepted.} The hosted run ended in failure at 07:28:38 Eastern (12:28:38 UTC). Fresh bridge preflight and producer recovery completed, but no final compiler exit, resource, axiom, or cleanup verdict is available. The heavy step began 51m04s before the enclosing job ended; this is step elapsed time, not compiler timing, and is below the configured 3,600-second compiler bound. The artifact list is empty and log retrieval returned \code{BlobNotFound}. GitHub's annotation reports that the hosted runner lost communication with the server. The underlying cause remains undetermined; neither compiler timeout nor OOM is established. No rerun was made. \refe{15}")
    analytic_detail = (
        r"The final combined audit accepted six roots, and the separate conductor job accepted the same three arithmetic roots. The final pass reused 147 validated modules of a 149-module closure; the conductor and audit modules were freshly compiled. This final phase took 6.02 seconds at 7,437,560 KiB peak RSS. The separate conductor compile took 4.04 seconds at 7,381,360 KiB. These timings are for the fresh final work, not a rebuild of all 149 modules. Seventeen auditor controls and nine seed controls passed; archive readback verified all 582 analytic and 39 conductor manifest entries. \refe{7}\refe{8}")
    replay_text = state_text(replay,
        r"\textbf{The bounded two-root replay passed.} Both the stock Lean checker and a separately source-built independent implementation accepted the identical exported proof stream. This is a terminal R result for the named roots, with exact proof bytes and checker identities retained. \refe{3}",
        r"The two-root replay has no terminal accepted receipt in this snapshot. Its intended scope is limited to the two named unconditional roots. \refe{3}")
    probe = data["million_probe"]
    probe_text = (
        r"The recovered stream was then submitted unchanged to one source-built "
        r"\code{con-ron} process, with a 300-second wall limit and a 6 GiB address-space "
        r"limit. It ended \textbf{INCOMPLETE}, exit 124, after 300.028 seconds. Parsing "
        r"reported 136,041 declarations; the last progress report showed 62,752 "
        r"declarations (46\%) checked at 291.124 seconds. No terminal acceptance line "
        r"was produced.\par "
        r"Measured peak RSS was 1,186,324 KiB (about 1.13 GiB), with 570.371 user "
        r"CPU seconds, 9.641 system CPU seconds, and zero major page faults. The "
        r"logs show no allocation failure. Measurements use Python "
        r"\code{resource.getrusage} and sixty process snapshots because GNU time was "
        r"unavailable locally. These measurements identify the new probe's explicit "
        r"time limit; they do not diagnose the older cancelled hosted run.\par "
        r"No stock-checker rerun was attempted. There is still no million-domain "
        r"dual-checker R verdict and no ten-million-domain replay claim. Partial "
        r"progress is a resource observation, not proof acceptance. The machine-readable "
        r"record is \code{million-recovery/replay-probe/PROBE-VERDICT.json}, with "
        r"\code{con-ron-resource.json} and unchanged input digests.")
    scopes = {
        "finite": "K: all moduli through 10,000,000; cleanup failure retained.",
        "tail": "K: eight roots; actual arithmetic tail and sharpness consequences.",
        "full_composition": "K: four actual global roots; " + ("two analytic premises remain." if full["status"] == "PASS" else "terminal verdict not recorded."),
        "small_replay": "R: precisely tail arithmetic and no strictness at three.",
        "lls_source": "I: exact source recovery, without theorem acceptance.",
        "lls_bridge": "K: precise external nonvanishing implication.",
        "conductor_budget": "K: three arithmetic links; middle exclusions remain open.",
        "grh_composition": "K: four global roots with exact GRH argument; " + ("accepted." if join["status"] == "PASS" else "terminal verdict pending." if join["status"] == "PENDING" else "no accepted terminal verdict."),
        "negative_shift_estimates": "K: three grouped pointwise estimates; family summability and the explicit formula remain open.",
        "cleanup": "E: corrected bounded cleanup controls."
    }
    status_rows = "\n".join(tex(study["label"]) + " & " + status_tex(study, table=True) + " & " + tex(scopes[key]) + r"\\" for key, study in studies.items())
    order = [(1,"finite"),(2,"tail"),(3,"small_replay"),(4,"full_composition"),(5,"cleanup"),(6,"lls_source"),(7,"lls_bridge"),(8,"conductor_budget"),(15,"grh_composition")]
    negative = studies.get("negative_shift_estimates")
    negative_result = ""
    if negative is not None:
        order.append((17, "negative_shift_estimates"))
        negative_result = r"\minor{Separate K evidence for pointwise estimates}" + state_text(negative,
            r"Three grouped roots in \code{FM06.W09.NegativeShift} are accepted: \code{zeroGeometry}, \code{gammaGeometry}, and \code{pairDomination}. With $0<a<1/2$ and explicit critical-line or parity hypotheses, they prove shifted-point geometry and a uniform pointwise pair bound. The critical-line equation remains an input; this gate does not derive it from GRH. Family summability, the explicit-formula identity, and every middle-cell exclusion remain open. No R verdict is added. Fresh module: 4.55 s and 7,414,612 KiB peak RSS; audit: 3.58 s and 7,380,632 KiB. \refe{17}",
            r"The separate elementary-estimates gate has no terminal accepted receipt in this snapshot.")
    ledger = r"\begingroup\small\setlength{\parskip}{3pt}" + "\n" + "\n\n".join(evidence_entry(number, studies[key], data["repository"]) for number,key in order)
    million = data["proof_streams"]["million"]
    ledger += r"\hypertarget{e9}{}\textbf{E9. Million-domain export.} \href{https://github.com/" + data["repository"] + "/actions/runs/" + str(million["run_id"]) + "}{Run " + str(million["run_id"]) + "}; no R verdict. Artifact " + str(million["artifact_id"]) + r".\par\endgroup"
    if join["status"] == "PASS":
        final = "Actual global proof objects now compose the finite evidence, uniform-tail arithmetic, and precise LLS adapter. Equality at three, strictness above three, and coefficient optimality remain conditional on exactly MiddlePremises and Erdos985.DirichletLNonvanishingRightOfHalf. The latter hypothesis is explicit and is not proved by this development."
    elif full["status"] == "PASS":
        final = "Actual global proof objects combine finite evidence and the arithmetic tail. Equality at three, strictness above three, and coefficient optimality retain MiddlePremises and LLSOutside."
        if join["status"] == "NOT_ACCEPTED":
            final += " The precise GRH-to-LLS adapter is separately accepted. The GRH specialization has no terminal acceptance after the runner lost communication; the underlying cause is undetermined."
        else:
            final += " The precise GRH-to-LLS adapter is accepted, while its actual global specialization remains " + join["status"].lower() + "."
    else:
        final = "Finite evidence, uniform-tail arithmetic, and the lightweight sharpness consequences are accepted separately. Actual finite-plus-tail composition remains " + full["status"].lower() + " in this snapshot."
    final += " Independent replay is accepted for its two named unconditional roots. The complete middle argument and intended finite/global replay remain open."
    if join["status"] == "PASS":
        premise_tex = r"\mathsf{MiddlePremises}\land\mathsf{DirichletLNonvanishingRightOfHalf}"
        formal_intro = r"The accepted actual GRH specialization establishes"
        premise_md = "`MiddlePremises` and `Erdos985.DirichletLNonvanishingRightOfHalf`"
    elif full["status"] == "PASS":
        premise_tex = r"\mathsf{MiddlePremises}\land\mathsf{LLSOutside}"
        formal_intro = r"The accepted actual finite-plus-tail composition establishes"
        premise_md = "`MiddlePremises` and `LLSOutside`"
    else:
        premise_tex = r"\mathsf{FinitePremise}\land\mathsf{MiddlePremises}\land\mathsf{LLSOutside}"
        formal_intro = r"The accepted lightweight assembly establishes"
        premise_md = "`FinitePremise`, `MiddlePremises`, and `LLSOutside`"
    priority = (r"\item Establish the complete twelve-cell middle argument, from generation failure and an annihilator to the explicit-formula contradiction."
                r"\item Obtain the intended finite/global proof export and terminal independent replay without transferring the two-root R result to that larger scope.")
    if join["status"] == "NOT_ACCEPTED":
        priority = r"\item Recover host diagnostics or choose a controlled execution environment before retrying the actual GRH composition." + priority
    elif join["status"] != "PASS":
        priority = r"\item Obtain the terminal actual GRH specialization, keeping the exact nonvanishing hypothesis explicit." + priority
    grh_custody_text = ""
    grh_custody_reference = ""
    grh_custody = data.get("grh_custody")
    if grh_custody is not None:
        grh_custody_url = "https://github.com/" + data["repository"] + "/tree/" + grh_custody["source_commit"] + "/" + grh_custody["path"]
        grh_custody_text = (r"The actual GRH specialization archive is also preserved in Git: "
                           + f"{grh_custody['zip_bytes']:,}" + r" bytes, with its exact digest and Git-object readback retained. \refe{14}")
        grh_custody_reference = (r" The \href{" + grh_custody_url + r"}{actual GRH specialization archive} has a separate verified custody record.")
    connections = data["connections_custody"]
    connections_url = "https://github.com/" + data["repository"] + "/tree/" + connections["source_commit"] + "/" + connections["path"]
    connections_text = ("The expanded connections set preserves " + str(connections["archives"]) + " exact ZIPs (" + f"{connections['zip_bytes']:,}" + " bytes) for the accepted composition and analytic studies and their retained failed attempts. All " + str(connections["archives"]) + " Git blobs passed independent byte-size and Git-object readback. Together the initial and expanded sets contain " + str(connections["total_archives"]) + " archives, " + f"{connections['total_zip_bytes']:,}" + r" bytes. \refe{14}")
    connections_reference = (r"The \href{" + connections_url + r"}{expanded " + str(connections["archives"]) + r"-archive connections tree} was preserved by \href{https://github.com/" + data["repository"] + "/actions/runs/" + str(connections["run_id"]) + "}{accepted custody run " + str(connections["run_id"]) + "}.")
    replacements = {
        "SNAPSHOT": tex(snapshot), "COMPOSITION_EXEC": composition_exec, "STATUS_ROWS": status_rows,
        "COMPOSITION_DETAIL": composition_detail, "COMPOSITION_RESOURCES": full_resources,
        "LLS_STATUS": lls_text, "BUDGET_STATUS": budget_text, "REPLAY_STATUS": replay_text,
        "GRH_JOIN_DETAIL": join_detail, "ANALYTIC_ACCEPTANCE": analytic_detail,
        "GLOBAL_PREMISE_LINE": premise_tex, "FORMAL_INTRO": formal_intro,
        "PREMISE_COUNT": "two" if full["status"] == "PASS" else "three",
        "IMMEDIATE_PRIORITIES": priority,
        "MILLION_PROBE": probe_text,
        "CONNECTIONS_CUSTODY": connections_text,
        "CONNECTIONS_CUSTODY_REFERENCE": connections_reference,
        "GRH_CUSTODY": grh_custody_text,
        "GRH_CUSTODY_REFERENCE": grh_custody_reference,
        "NEGATIVE_SHIFT_RESULT": negative_result,
        "EVIDENCE_LEDGER": ledger,
        "GATE_COMPOSITION": ("Accepted; preserve its actual source, objects, six printed targets, and terminal resource/axiom receipt." if full["status"] == "PASS" else "Obtain the terminal four-root verdict from the actual finite and tail proof objects in one environment."),
        "GATE_LLS": ("Accepted implication from the explicit Dirichlet nonvanishing premise; retain that premise and its exact source pin." if lls["status"] == "PASS" else "Compile the pinned LLS theorem and exact adapter; keep the Dirichlet nonvanishing premise explicit."),
        "GATE_GRH_JOIN": ("Accepted actual join; retain MiddlePremises and the exact Dirichlet nonvanishing hypothesis as its remaining arguments." if join["status"] == "PASS" else "Not accepted: the failed hosted run has no terminal compiler/axiom receipt. Recover diagnostics and specify a controlled new gate; no automatic rerun." if join["status"] == "NOT_ACCEPTED" else "Obtain the terminal four-root global join of actual finite/tail evidence and the accepted GRH-to-LLS adapter."),
        "FINAL_INTERPRETATION": tex(final),
    }
    source = (HERE / "report-template.tex").read_text()
    for key,value in replacements.items():
        source = source.replace("@@"+key+"@@",value)
    require(not re.search(r"@@[A-Z_]+@@", source), "unfilled report token")
    (HERE / (STEM + ".tex")).write_text(source)
    rows = "\n".join("| " + s["label"] + " | " + s["status"].replace("_", " ") + " (" + s["kind"] + ") | " + s["note"] + " |" for s in studies.values())
    links = "\n".join("- **" + s["label"] + "**: " + ("[run " + str(s["run_id"]) + "](https://github.com/" + data["repository"] + "/actions/runs/" + str(s["run_id"]) + ")" if s.get("run_id") else "no terminal run recorded") + ("; source `" + s["source_commit"] + "`" if s.get("source_commit") else "") + "." for s in studies.values())
    markdown = f"""# FM-06 W09 continuation\n\nSnapshot: {snapshot}.\n\n## Outcome and exact scope\n\n{final}\n\n| Study | Status | Scope |\n| --- | --- | --- |\n{rows}\n\n## Formal conclusion\n\nLet $c_* = 2/(\\log 3)^2$, $B(n)=c_*(\\log n)^2$, and $G(n,y)$ mean that generation has not failed by natural cutoff $y$. The accepted lightweight assembly proves, from `FinitePremise`, `MiddlePremises`, and `LLSOutside`,\n\n$$\\forall n\\ge3,\\quad\\exists y\\in\\mathbb N:\\ G(n,y)\\land y\\le B(n)\\land\\bigl(y=B(n)\\iff n=3\\bigr).$$\n\nIt also proves strictness for $n>3$ and `WeakUniversal c ↔ sharpConstant ≤ c` under the same premises. Equality describes the witness in the existing interface; no least-cutoff function is introduced. `noStrictAtThree` is unconditional. The actual four-root composition status is **{full['status']}**.\n\n## Independent replay\n\nThe accepted replay covers exactly `FM06.W09.TailAdapter.tailArithmetic` and `FM06.W09.SharpAssembly.noStrictAtThree`. The same 161,975,723-byte, 3,013,590-record proof stream passed the stock checker and source-built con-ron; the latter accepted 27,100 declarations. Its SHA-256 is `1bd1a10b68274c0130a29bfe066752d177d5281f3c664c2911042f96e3cc1e83`. Stock replay took 26.86 s at 359,280 KiB peak RSS; con-ron took 4.70 s at 246,780 KiB.\n\nThis is not replay of all eight tail roots, the finite ten-million result, or the actual global composition. The older million-domain stream was recovered and fully inventoried (1,332,467,933 bytes; 24,619,215 records; SHA-256 `8cee3b90768ba2d3e32904e2b2177c442416e427620f8fd68d265a8d6b791f1d`). Its stock log/time are empty and its independent terminal receipt is absent. It has no R verdict.\n\n## Remaining analytic work\n\n`MiddlePremises` still has twelve analytic exclusion fields. The prior 27-cell numerical reproduction and thirty elementary endpoints do not discharge those fields. The precise LLS bridge status is **{lls['status']}**; it keeps `Erdos985.DirichletLNonvanishingRightOfHalf` explicit. This proposition says that every Dirichlet $L$-function is nonzero to the right of $\\Re s=1/2$, excluding the trivial-character pole at $s=1$. It is not proved by the bridge. The three conductor logarithm-budget roots are **{budget['status']}** and do not by themselves establish an explicit-formula contradiction.\n\n## Resources and preservation\n\nThe accepted finite closure has 2,100 producer objects and 89,461,723,864 logical import bytes. The actual composition protocol restores exact accepted objects and uses one new heavy compilation; it skips repeated producer, aggregate, finite, and tail recompilation. The earlier approximately 11.4 GiB RSS maximum is a measured precedent, not a future guarantee.\n\nThe original full100 scientific step passed before unmount failed with exit 32. The old million replay cancellation and the earlier defective cleanup diagnostic are retained. The corrected cleanup control run passed ten unit and three live Linux controls. Engineering success is distinguished from mathematical K acceptance and independent R acceptance.\n\n## Evidence links\n\n{links}\n\n- **Older million-domain run**: [48485977874](https://github.com/{data['repository']}/actions/runs/48485977874).\n- **Global interface source**: [exact twelve-cell obligations](https://github.com/{data['repository']}/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/ci/w09-global-envelope/W09GlobalEnvelope.lean).\n- **Pinned LLS source**: [senamakel/lls-grh](https://github.com/senamakel/lls-grh/tree/649ccd812871bba1c41e7a9783ac267d4bdce574).\n\n## Regeneration\n\nUpdate `resultsinputs.json` with terminal receipts and their run/source/artifact identities, then run `python3 build_report.py --compile --stamp-now`. The builder rejects PASS for proof studies without an accepted receipt and the expected roots. The PDF is compiled directly from the generated TeX. See the full PDF for all twelve interval obligations, resource tables, exact artifact digests, and continuation gates.\n"""
    probe_md = """\n\n### Measured million-domain probe\n\nThe recovered million-domain bytes were submitted unchanged to a single source-built con-ron process with a 300-second wall limit and a 6 GiB address-space limit. It ended **INCOMPLETE**, exit 124, after 300.028 seconds. Parsing reported 136,041 declarations; the final progress report showed 62,752 declarations (46%) checked at 291.124 seconds. Peak RSS was 1,186,324 KiB (about 1.13 GiB); user/system CPU was 570.371/9.641 seconds; major page faults were zero. The explicit time limit ended this probe; no allocation failure was observed.\n\nResources were measured with Python `resource.getrusage` and sixty process snapshots because GNU time was unavailable. No stock-checker rerun occurred and no terminal independent acceptance was produced. This result does not establish a million-domain R verdict or diagnose the cause of the older hosted cancellation. The probe's exact checker executable SHA-256 is `dfaa167dd8f13b81cdde903d6d736752817a58202bc1d0eb4f2c2c99dc9c5f74`.\n"""
    markdown = markdown.replace("\n## Remaining analytic work", probe_md + "\n## Remaining analytic work")
    markdown = markdown.replace(
        "The accepted lightweight assembly proves, from `FinitePremise`, `MiddlePremises`, and `LLSOutside`,",
        "The strongest actual composition accepted at this snapshot proves, from " + premise_md + ",")
    markdown = markdown.replace(
        "The actual four-root composition status is **" + full["status"] + "**.",
        "The actual finite-plus-tail composition is **" + full["status"] + "**. The further actual GRH specialization is **" + join["status"].replace("_", " ") + "**. " + ("Its accepted remaining parameters are " if join["status"] == "PASS" else "The unaccepted source targets retain ") + "`MiddlePremises` and `Erdos985.DirichletLNonvanishingRightOfHalf`.")
    if join["status"] == "NOT_ACCEPTED":
        failed_join_md = "\n\n### Actual GRH join: no terminal acceptance\n\nRun 48535167521 / job 149112483022 ended in failure at **7:28:38 a.m. Eastern (12:28:38 UTC)**. GitHub's live annotation reports that the hosted runner lost communication with the server. The underlying cause is undetermined. The interval from the heavy-step start to job completion was 51m04s, less than the configured 3,600-second compiler bound; this is metadata-derived step elapsed time, not a measured compiler duration or timeout verdict.\n\nFresh bridge preflight and producer recovery completed, but no final compiler exit, resource, global-root/axiom, or cleanup verdict is available. The artifact list is empty and log retrieval returned `BlobNotFound`. Stale `in_progress`/pending step markers persisted after the enclosing job ended. No OOM or compiler-timeout diagnosis is established, and no automatic rerun occurred. The exact terminal metadata, empty artifact response, and retrieval errors are retained in `receipts/grh_composition/`. The strongest accepted actual global type therefore remains `MiddlePremises` plus `LLSOutside`; the precise GRH-to-LLS implication is accepted separately.\n"
        markdown = markdown.replace("\n## Independent replay", failed_join_md + "\n## Independent replay")
    if full["status"] == "PASS":
        full_receipt = json.loads((HERE / full["receipt_path"]).read_text())
        resource_md = "The newly compiled actual finite-plus-tail module took **" + full_receipt["wall_time"] + "**, with **" + f"{full_receipt['peak_rss_kib']:,}" + " KiB** maximum RSS. It recorded 25.02 user CPU seconds, 84.89 system CPU seconds, 22% CPU, and 1,443,174 major page faults. These are measurements of the whole import-and-compile process, not an isolated theorem-elaboration benchmark. The production Btrfs image was cleanly unmounted, its loop detached, and the study swap deactivated before backing-file removal. This successful cleanup is separately recorded from mathematical acceptance."
        markdown = markdown.replace("## Resources and preservation\n", "## Resources and preservation\n\n" + resource_md + "\n")
    analytic_md = "The final six-root analytic audit passed using 147 verified prior modules and two freshly compiled modules within a 149-module closure. The final fresh work took 6.02 s at 7,437,560 KiB maximum RSS; the independent conductor compile took 4.04 s at 7,381,360 KiB. These are final-stage timings, not the cost of rebuilding the entire closure. Seventeen auditor and nine seed controls passed. All 582 analytic and 39 conductor artifact-manifest entries were verified. The 147 reused analytic modules are authenticated by their producer archive, source hashes, recorded compiler release/flags, and manifest. The original producer record lacks compiler-executable hashes and external-cache object hashes; no stronger binary-identity or R claim is inferred."
    markdown = markdown.replace("## Resources and preservation\n", analytic_md + "\n\n## Resources and preservation\n")
    appendix_md = "\n\n### Next explicit-formula proof contracts\n\nThe [source review and execution appendix](EXPLICIT-FORMULA-START.md) compares a direct paired-proof extension, analytic continuation in the shift, and exact natural-to-real cutoff transport. For the original twelve cells, exact input readback gives `11/50 ≤ a ≤ 23/50`. Under the explicit GRH hypothesis, `Re(rho+a) ≤ 24/25 < 1`, so the existing pair-integral domination applies. A wider-strip estimate is unnecessary for this fixed route. The negative-shift identity, gamma head/tail estimates, cutoff handling, reflected derivative, and downstream cell contradictions remain open. This source investigation creates no new K or R verdict.\n"
    markdown = markdown.replace("\n## Resources and preservation", appendix_md + "\n## Resources and preservation")
    if negative is not None and negative["status"] == "PASS":
        negative_md = "The appendix retains the original source-only proposal and now includes a dated execution note for the three accepted support roots. The separate accepted K study adds `FM06.W09.NegativeShift.zeroGeometry`, `gammaGeometry`, and `pairDomination`: three grouped pointwise estimates under `0<a<1/2` and explicit critical-line or parity hypotheses. It does not derive the critical-line equation from GRH, prove family summability, establish the explicit-formula identity, or close a middle cell. It adds no independent replay verdict. The fresh module took 4.55 s at 7,414,612 KiB maximum RSS; its audit took 3.58 s at 7,380,632 KiB.\n\n"
        markdown = markdown.replace("## Resources and preservation\n", negative_md + "## Resources and preservation\n")
        markdown = markdown.replace("The negative-shift identity, gamma head/tail estimates, cutoff handling, reflected derivative, and downstream cell contradictions remain open.", "The accepted geometry supports the gamma head/tail treatment; family summability, the negative-shift identity, cutoff handling, reflected derivative, and downstream cell contradictions remain open.")
    retained_md = "\n\n## Retained analytic attempts\n\n"
    for attempt in data["retained_attempts"]:
        retained_md += "- [Run " + str(attempt["run_id"]) + "](https://github.com/" + data["repository"] + "/actions/runs/" + str(attempt["run_id"]) + "), source `" + attempt["source_commit"] + "`: **" + attempt["status"] + "**. " + attempt["cause"] + "\n"
    markdown = markdown.replace("\n## Evidence links", retained_md + "\n## Evidence links")
    custody = data["custody"]
    custody_url = "https://github.com/" + data["repository"] + "/tree/" + custody["source_commit"] + "/" + custody["path"]
    custody_md = f"""\n\n### Exact evidence archives in Git\n\nThe [durable evidence tree]({custody_url}) at commit `{custody['source_commit']}` preserves six exact ZIP archives totaling 262,365,183 bytes. The small-replay ZIP contains the raw proof stream and checker binaries. The million-export ZIP uses four parts of at most 64 MiB; all nine archive objects passed byte-size and Git-object readback. `CUSTODY.json` and `CUSTODY-SHA256SUMS` identify the set. The [custody workflow](https://github.com/{data['repository']}/actions/runs/{custody['run_id']}) passed.\n\nFrom the checked-out `evidence/` directory, restore to an output path that does not yet exist:\n\n```bash\npython3 restore_archive.py million-export/ARCHIVE.json /tmp/million.zip\n```\n\nThe helper verifies every part and the reconstructed archive before reporting success; it does not extract the ZIP. Select another archive's `ARCHIVE.json` for a one-part archive. Preservation is evidence of byte custody and does not change a theorem or replay verdict.\n"""
    connections = data["connections_custody"]
    connections_url = "https://github.com/" + data["repository"] + "/tree/" + connections["source_commit"] + "/" + connections["path"]
    custody_md += f"\nThe [connections evidence tree]({connections_url}) at commit `{connections['source_commit']}` preserves {connections['archives']} exact ZIPs totaling {connections['zip_bytes']:,} bytes: accepted composition and analytic studies and their retained failed attempts. All {connections['archives']} Git blobs passed independent byte-size and Git-object readback after [custody run {connections['run_id']}](https://github.com/{data['repository']}/actions/runs/{connections['run_id']}). The initial and expanded custody sets contain {connections['total_archives']} archives totaling {connections['total_zip_bytes']:,} bytes.\n"
    if grh_custody is not None:
        custody_md += f"\nThe [actual GRH specialization archive]({grh_custody_url}) is also preserved at commit `{grh_custody['source_commit']}`: {grh_custody['zip_bytes']:,} exact bytes, with its artifact digest and Git-object readback retained.\n"
    markdown = markdown.replace("\n## Evidence links", custody_md + "\n## Evidence links")
    (HERE / "CONTINUATION.md").write_text(markdown)
    (HERE / "report-validation.json").write_text(json.dumps({"status":"PASS", "scope":"report input/receipt consistency only", "verified_receipts":verified, "snapshot_utc":data["snapshot_utc"]},indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, default=HERE / "resultsinputs.json")
    parser.add_argument("--compile", action="store_true")
    parser.add_argument("--engine", choices=("auto", "tectonic", "pdflatex"), default="auto")
    parser.add_argument("--stamp-now", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.inputs.read_text())
    if args.stamp_now:
        data["snapshot_utc"] = datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
        args.inputs.write_text(json.dumps(data,indent=2)+"\n")
    verified = validate(data)
    render(data, verified)
    if args.compile:
        engine = args.engine
        if engine == "auto":
            engine = "tectonic" if shutil.which("tectonic") else "pdflatex"
        if engine == "tectonic":
            with (HERE / "latex-build.log").open("w") as log:
                subprocess.run(["tectonic", "--keep-logs", "--outdir", str(HERE), STEM+".tex"], cwd=HERE, stdout=log, stderr=subprocess.STDOUT, check=True)
        else:
            for attempt in range(2):
                with (HERE / ("latex-build-"+str(attempt+1)+".log")).open("w") as log:
                    subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error",STEM+".tex"],cwd=HERE,stdout=log,stderr=subprocess.STDOUT,check=True)
        from pypdf import PdfReader
        pages=len(PdfReader(HERE/(STEM+".pdf")).pages)
        require(6 <= pages <= 10, "report page count outside requested range: "+str(pages))
        print(json.dumps({"status":"PASS","pages":pages,"pdf":str(HERE/(STEM+".pdf"))}))
    else:
        print(json.dumps({"status":"PASS","tex":str(HERE/(STEM+".tex"))}))


if __name__ == "__main__":
    main()
