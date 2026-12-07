"""Cross-check the named roots, terminal checker receipts, and joint export identity."""

import argparse
import hashlib
import json
from pathlib import Path
import re


def receipt(checks, name):
    return json.loads((checks / name).read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("integration", type=Path)
    args = parser.parse_args()
    integration = args.integration.resolve()
    checks = integration / "checks"
    roots = {f"FM06.ShortProvider.{name}" for name in ("bach", "miller", "decidesPrime")}
    providers = {"FM06.ShortProvider.premise", "LFunction_ne_zero_of_half_lt_re"}
    standard = {"propext", "Classical.choice", "Quot.sound"}
    inventory = receipt(checks, "integrated-roots.json")
    events = (checks / "application-build.log").read_text()
    assert set(inventory["roots"]) == roots | providers
    assert set(inventory["axiom_declarations"]) == standard
    assert all(row["proof_id"] > 0 for row in inventory["roots"].values())
    for root in roots | {"FM06.ShortProvider.premise"}:
        match = re.search(rf"'{re.escape(root)}' depends on axioms: \[([^\]]+)\]", events)
        assert match and set(match[1].split(", ")) == standard, root

    before = {fname: digest for digest, fname in (
        line.split() for line in (checks / "integrated-before.sha256").read_text().splitlines())}
    assert set(before) == {"ShortApplications.ndjson", "ShortChallenge.ndjson"}
    assert before["ShortApplications.ndjson"] == inventory["sha256"]
    after = (checks / "integrated-after.log").read_text().splitlines()
    assert set(after) == {fname + ": OK" for fname in before}
    for name, digest in before.items():
        with (integration / name).open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == digest, name
    assert (integration / "ShortApplications.ndjson").stat().st_size == inventory["bytes"]

    stock = receipt(checks, "application-stock.json")
    compare = receipt(checks, "application-compare.json")
    assert stock["input_sha256"] == inventory["sha256"]
    assert stock["input_bytes"] == inventory["bytes"]
    if stock["accepted"]:
        assert stock["exit"] == 0
        assert "Lean default kernel accepts the solution" in (checks / "application-stock.stdout").read_text()

    comparison_log = (checks / "application-compare.log").read_text()
    if compare["accepted"]:
        assert compare["exit"] == 0 and set(compare["matched_theorems"]) == roots
        counts = re.search(r"accepted ([0-9]+) declarations, .*\(([0-9]+) declarations accepted\) \(--verified\)",
                           comparison_log)
        assert counts, "The comparison's terminal declaration counts are missing."
        challenge_count, solution_count = map(int, counts.groups())
        plain = None
    else:
        challenge_count = solution_count = None
        plain = receipt(checks, "application-conron.json")
        assert plain["input_sha256"] == inventory["sha256"]
        if plain["accepted"]:
            assert plain["exit"] == 0 and plain["declarations"] > 0
            solution_count = plain["declarations"]

    print(json.dumps({"bytes": inventory["bytes"], "sha256": inventory["sha256"],
                      "challenge_sha256": before["ShortChallenge.ndjson"],
                      "axioms": sorted(standard), "roots": inventory["roots"],
                      "stock": stock, "con_ron_compare": compare, "con_ron_proof_only": plain,
                      "con_ron_solution_declarations": solution_count,
                      "con_ron_challenge_declarations": challenge_count}, indent=2))


if __name__ == "__main__":
    main()
