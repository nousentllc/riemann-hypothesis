"""Download the exact first analytic build artifact for verified partial reuse."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

REPO = "nousentllc/riemann-hypothesis"
RUN = 48530310104
HEAD = "2451cb8332fa5877488ab29cd307f8dbdad1cc41"
ARTIFACT = 16400170201
SIZE = 48525041
SHA256 = "07555ab9c5fe219c1d93b5353097217aa45ca27c58dfe90b02b997c2efd962fc"


def require(value, reason):
    if not value:
        raise ValueError(reason)


def recover(destination):
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "repository identity")

    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + path]))

    run = api(f"actions/runs/{RUN}/attempts/1")
    require(run["id"] == RUN and run["run_attempt"] == 1 and run["head_sha"] == HEAD
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["path"] == ".github/workflows/fm06-w09-analytic-connections.yml"
            and run["head_repository"]["full_name"] == REPO, "exact original run identity")
    artifact = api(f"actions/artifacts/{ARTIFACT}")
    require(artifact["id"] == ARTIFACT and artifact["size_in_bytes"] == SIZE
            and artifact["digest"] == "sha256:" + SHA256 and not artifact["expired"]
            and artifact["name"] == f"fm06-w09-analytic-connections-{RUN}-1"
            and artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == HEAD, "exact original artifact identity")
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
    subprocess.run(["curl", "--retry", "3", "--fail", "--silent", "--show-error", "--location",
                    "--header", "@-", "--output", str(destination),
                    f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"],
                   input=headers.encode(), check=True)
    require(destination.stat().st_size == SIZE
            and hashlib.sha256(destination.read_bytes()).hexdigest() == SHA256,
            "downloaded original artifact bytes")
    destination.with_suffix(".metadata.json").write_text(
        json.dumps({"run": run, "artifact": artifact}, indent=2) + "\n")
    print(json.dumps({"status": "EXACT-PRIOR-BUILD-RECOVERED", "run": RUN,
                      "artifact": ARTIFACT, "sha256": SHA256, "size": SIZE}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    recover(parser.parse_args().destination)
