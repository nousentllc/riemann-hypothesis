"""Replay the three archived omission controls with the chosen Lean and con-ron executables."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect_fixture(data):
    """Read the name and theorem records used in these small, fixed control fixtures."""
    names = {0: ""}
    roots = []
    for line in data.splitlines():
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            return roots, False
        if "in" in record:
            name = record["str"]
            names[record["in"]] = ".".join(filter(None, [names[name["pre"]], name["str"]]))
        if "thm" in record:
            theorem = record["thm"]
            if isinstance(theorem.get("value"), int) and isinstance(theorem.get("type"), int):
                roots.append(names[theorem["name"]])
    return roots, True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--con-ron", required=True, type=Path)
    args = parser.parse_args()
    tools = {"leanchecker": args.lean.resolve(), "con-ron": args.con_ron.resolve()}
    old = json.loads((HERE / "result.json").read_text())
    result = {"binary_sha256": {name: digest(p.read_bytes()) for name, p in tools.items()}, "cases": {}}
    for filename, expected in old["cases"].items():
        data = (HERE / filename).read_bytes()
        if digest(data) != expected["sha256"] or len(data) != expected["bytes"]:
            raise ValueError("Fixture identity changed: " + filename)
        roots, formed = inspect_fixture(data)
        count = 2 if filename == "complete.ndjson" else 1
        if roots != old["requested_roots"][:count] or formed != (filename != "incomplete-final-record.ndjson"):
            raise ValueError("Unexpected fixture coverage: " + filename)
        case = {"bytes": len(data), "sha256": digest(data), "complete_named_proofs": roots,
                "well_formed": formed, "checks": {}}
        for name, exe in tools.items():
            command = [str(exe), "--from-export"] if name == "leanchecker" else [str(exe), "--verified", "--jobs=1"]
            run = subprocess.run([*command, filename], cwd=HERE, capture_output=True, text=True)
            status = expected["checkers"][name]["exit"]
            output = run.stdout + run.stderr
            if run.returncode != status:
                raise ValueError(f"{filename} {name}: expected {status}, saw {run.returncode}")
            if status == 0:
                affirmative = ("Lean default kernel accepts the solution" if name == "leanchecker"
                               else f"accepted {count} declaration")
                if affirmative not in output:
                    raise ValueError("Missing affirmative checker diagnostic")
            case["checks"][name] = {"exit": run.returncode, "output": output.strip()}
        result["cases"][filename] = case
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
