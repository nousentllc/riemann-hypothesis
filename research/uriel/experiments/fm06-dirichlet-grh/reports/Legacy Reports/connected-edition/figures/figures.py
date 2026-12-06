"""Redraw two measured figures. Use --extract EVIDENCE_ROOT to refresh their inputs."""
from argparse import ArgumentParser
import csv
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D


HERE = Path(__file__).resolve().parent
STAGES = ("export", "leanchecker", "conron")
LABELS = ("Export", "Lean checker", "con-ron")
COLORS = ("#286986", "#cb7342", "#235648")
META = {"CreationDate": datetime(2026, 12, 3, tzinfo=timezone.utc),
        "ModDate": datetime(2026, 12, 3, tzinfo=timezone.utc)}


def load_run(root, name, sources):
    path = root / name / "comparison.json"
    raw = path.read_bytes()
    sources[str(path.relative_to(root))] = sha256(raw).hexdigest()
    return json.loads(raw)


def save_table(name, rows):
    with (HERE / name).open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def extract(root):
    sources, cohort, trace = {}, [], []
    names = ["linux-runner-pilot", *[f"linux-bounded-{n:02}" for n in range(2, 10)], "linux-joint-25"]
    for name in names:
        run = load_run(root, name, sources)
        if name.endswith("pilot"):
            assert run["verified_acceptance"] is True
            data = run["linux_records"]
            stages, label = data, "Pilot"
        elif name.endswith("25"):
            data = run["joint"]
            assert data["terminal"]["leanchecker"] and data["terminal"]["conron_verified"]
            stages, label = data["stages"], "Joint 25"
        else:
            assert all(run["terminal_acceptance"][k] for k in ("leanchecker", "con-ron --verified"))
            data = run["bounded"]
            stages, label = data["stages"], name.removeprefix("linux-").capitalize()
        for stage in STAGES:
            measured = stages[stage]
            if "exit" in measured:
                assert measured["exit"] == 0
            cohort.append(dict(run=label, stage=stage, roots=len(data["stream"]["roots"]),
                               proof_bytes=data["stream"]["bytes"], wall_seconds=measured["wall_seconds"],
                               peak_rss_bytes=measured["max_rss_bytes"]))
    raw = load_run(root, "linux-full-provider", sources)
    trace.append(dict(storage="Ordinary", seconds=raw["stages"]["export"]["wall_seconds"],
                      output_bytes=raw["partial_export"]["bytes"],
                      free_bytes=raw["stages"]["export"]["disk_free_min"]))
    for name, label in (("linux-full-provider-compressed", "Cache and output"),
                        ("linux-full-provider-output-only", "Output only")):
        run = load_run(root, name, sources)
        assert run["entered_stages"][-1] == "export" and not run["full_provider_verified"]
        for row in run["export_trace"]:
            trace.append(dict(storage=label, seconds=row["export_wall_seconds"],
                              output_bytes=row["logical_stream_bytes"], free_bytes=row["physical_free_bytes"]))
    save_table("cohort.csv", cohort)
    save_table("export-observations.csv", trace)
    (HERE / "input-sha256.json").write_text(json.dumps(sources, indent=2, sort_keys=True) + "\n")


def table(name):
    with (HERE / name).open(newline="") as file:
        return list(csv.DictReader(file))


def draw_cohort():
    measurements = table("cohort.csv")
    runs = list(dict.fromkeys(row["run"] for row in measurements))
    fig, (duration, memory) = plt.subplots(1, 2, figsize=(6.05, 3.55), sharey=True,
                                          gridspec_kw={"width_ratios": [1.5, 1]})
    for y, run in enumerate(runs):
        elapsed = 0
        for stage, color, marker in zip(STAGES, COLORS, ("o", "s", "^")):
            row, = [r for r in measurements if (r["run"], r["stage"]) == (run, stage)]
            minutes = float(row["wall_seconds"]) / 60
            duration.barh(y, minutes, left=elapsed, height=.58, color=color)
            memory.plot(float(row["peak_rss_bytes"]) / 2**30, y, marker=marker, color=color, ms=4)
            elapsed += minutes
    duration.set_yticks(range(len(runs)), runs)
    duration.invert_yaxis()
    duration.set_xlabel("Elapsed time (min)")
    memory.set_xlabel("Peak process RSS (GiB)")
    for ax in (duration, memory):
        ax.set_xlim(left=0)
        ax.grid(axis="x", color="#ddd", lw=.5)
        ax.set_axisbelow(True)
        ax.tick_params(axis="y", length=0)
    handles = [Line2D([], [], color=c, marker=m, ls="", label=l) for c, m, l in
               zip(COLORS, ("o", "s", "^"), LABELS)]
    fig.legend(handles=handles, loc="upper center", ncol=3, frameon=False)
    fig.subplots_adjust(top=.88, bottom=.15, left=.15, right=.98, wspace=.29)
    fig.savefig(HERE / "linux-cohort.pdf", metadata=META)
    plt.close(fig)


def draw_export():
    rows = table("export-observations.csv")
    fig, (output, disk) = plt.subplots(2, 1, figsize=(6.05, 3.65), sharex=True)
    for label, color, style in zip(("Cache and output", "Output only", "Ordinary"), COLORS, ("-", "--", "")):
        samples = [r for r in rows if r["storage"] == label]
        hours = [float(r["seconds"]) / 3600 for r in samples]
        for axis, field, unit in ((output, "output_bytes", 1e9), (disk, "free_bytes", 2**30)):
            data = [int(r[field]) / unit for r in samples]
            axis.plot(hours, data, color=color, ls=style, lw=1.6,
                      marker="x" if not style else None, label=label)
            if style:
                axis.plot(hours[-1], data[-1], marker="o", ms=3.5, color=color)
    for ax in (output, disk):
        ax.grid(axis="y", color="#ddd", lw=.5)
        ax.set_ylim(bottom=-1 if ax is disk else 0)
    output.set_ylabel("Export size (GB)")
    disk.set_ylabel("Free disk (GiB)")
    disk.set_xlabel("Hours since export started")
    fig.legend(*output.get_legend_handles_labels(), loc="upper center", frameon=False, ncol=3)
    fig.subplots_adjust(top=.86, bottom=.14, left=.14, right=.98, hspace=.2)
    fig.savefig(HERE / "export-growth.pdf", metadata=META)
    plt.close(fig)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extract", type=Path)
    args = parser.parse_args()
    if args.extract:
        extract(args.extract)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8, "pdf.fonttype": 42,
                         "axes.spines.right": False, "axes.spines.top": False})
    draw_cohort()
    draw_export()
