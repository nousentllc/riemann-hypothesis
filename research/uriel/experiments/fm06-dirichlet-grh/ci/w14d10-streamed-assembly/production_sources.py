"""Pin production artifacts to the effective job of each batch, including retries."""
import hashlib
import json
import os
import re
import subprocess

REPO = "nousentllc/riemann-hypothesis"
BRANCH = "experiments/fm06-w07-formal-closure"
RUN = 48485480115
PIN = "9df5699ca30b30774eaa2a22379af533887532ec"
PREFIX = f"actions/runs/{RUN}"
RELEASE = 476198405
TAG = "fm06-w14h-custody-48476546256-1"
PARTITION = "6188b28ce6c8e3c8283bbcb8391495987b93c129e494e8d579f381fc4f40b4d8"


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def api(path, multi=False):
    cmd = ["gh", "api"]
    if multi:
        cmd.extend(["--paginate", "--slurp"])
        path += ("&" if "?" in path else "?") + "per_page=100"
    return json.loads(subprocess.check_output(cmd + [f"repos/{REPO}/{path}"]))


def pages(path, key=None):
    return [item for page in api(path, multi=True) for item in (page[key] if key else page)]


def draft():
    r = api(f"releases/{RELEASE}")
    require(r["id"] == RELEASE and r["draft"] is True and r["tag_name"] == TAG, "wrong or public release")
    return r


def asset_name(a):
    return f'w14d9-{RUN}-b{a["batch"]:03d}-a{a["run_attempt"]}-artifact-{a["id"]}.zip'


def select(meta, jobs, artifacts, limit=None):
    require(meta["id"] == RUN and meta["head_sha"] == PIN and meta["head_branch"] == BRANCH
            and meta["head_repository"]["full_name"] == REPO and meta["event"] == "push"
            and meta["path"] == ".github/workflows/fm06-w14-odd-packed-10m.yml",
            "source provenance mismatch")
    require(limit in (None, 20, 100), "scope")
    if limit == 100:
        require(meta["status"] == "completed" and meta["conclusion"] == "success", "full run incomplete")
    latest = {}
    seen = set()
    for j in jobs:
        match = re.fullmatch(r"kernel \(([0-9]+)\)", j["name"])
        require(match and j["run_id"] == RUN and j["head_sha"] == PIN and j["head_branch"] == BRANCH,
                "unexpected job")
        i, attempt = int(match[1]), j["run_attempt"]
        require(0 <= i < 100 and j["name"] == f"kernel ({i})" and 1 <= attempt <= meta["run_attempt"]
                and (i, attempt) not in seen, "ambiguous job attempt")
        seen.add((i, attempt))
        if i not in latest or attempt > latest[i]["run_attempt"]:
            latest[i] = j
    require(set(latest) == set(range(100)), "incomplete job listing")
    selected = {}
    for i in range(100 if limit is None else limit):
        j = latest[i]
        if (j["status"], j["conclusion"]) != ("completed", "success"):
            require(limit is None, f"required batch {i} did not pass")
            continue
        attempt = j["run_attempt"]
        name = f"fm06-w14-odd-packed-10m-batch-{i}-{RUN}-{attempt}"
        matches = [a for a in artifacts if a["name"] == name]
        require(len(matches) == 1, f"missing or duplicate artifact for {i} attempt {attempt}")
        a = matches[0]
        source = a["workflow_run"]
        require(source["id"] == RUN and source["head_sha"] == PIN and source["head_branch"] == BRANCH
                and source["head_repository_id"] == source["repository_id"] == meta["repository"]["id"]
                and a["id"] > 0 and 0 < a["size_in_bytes"] < 2**31
                and re.fullmatch("sha256:[a-f0-9]{64}", a["digest"] or ""), "invalid artifact")
        selected[i] = dict(batch=i, job_id=j["id"], run_attempt=attempt, run=RUN, source_head=PIN,
                           **{k: a[k] for k in ("name","id","digest","size_in_bytes","expires_at","expired")})
    require(len({a["id"] for a in selected.values()}) == len(selected), "duplicate artifact id")
    return selected


def inventory(limit=None):
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "repository")
    m = api(PREFIX)
    jobs = pages(PREFIX + "/jobs?filter=all", "jobs")
    artifacts = pages(PREFIX + "/artifacts", "artifacts")
    require(api(PREFIX)["run_attempt"] == m["run_attempt"], "retry during inventory")
    return select(m, jobs, artifacts, limit)


def get(path, dest, digest, size):
    accept = "application/octet-stream" if path.startswith("releases/assets/") else "application/vnd.github+json"
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: {accept}\n"
    subprocess.run(["curl","--retry","3","--fail","--silent","--show-error","--location",
                    "--header","@-","--output",str(dest),f"https://api.github.com/repos/{REPO}/{path}"],
                   input=headers.encode(),check=True)
    require(dest.stat().st_size == size and sha(dest) == digest, "readback size or digest")


def fetch_zip(a, dest):
    # Archives are never selected from a release on name alone.
    if not a["expired"]:
        get(f'actions/artifacts/{a["id"]}/zip', dest, a["digest"][7:], a["size_in_bytes"])
        return "actions"
    draft()
    matches = [v for v in pages(f"releases/{RELEASE}/assets") if v["name"] == asset_name(a)]
    require(len(matches) == 1, "original archive unavailable")
    v = matches[0]
    require(v["size"] == a["size_in_bytes"] and v["digest"] == a["digest"], "archive metadata")
    get(f'releases/assets/{v["id"]}', dest, a["digest"][7:], a["size_in_bytes"])
    return f'draft:{RELEASE}:asset:{v["id"]}'
