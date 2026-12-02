"""Select exact high prime-power stages with a one-residue order certificate."""
import argparse
import json
from math import prod
from pathlib import Path

from probe_order_certificates import prime_divisors


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("lower", type=Path)
    args = cli.parse_args()
    selected = []
    report = {}
    for chunk in (3, 2, 1):
        rows = json.loads((args.lower / f"seeds{chunk}.json").read_text())
        covered = []
        unresolved = []
        for item in rows:
            matches = []
            for stage in item["stages"]:
                n = stage["n"]
                if n < 529:
                    continue
                p, = prime_divisors(n)
                size = n - n//p
                residues = [prod(w) % n for w in stage["words"]]
                witnesses = [a for a in residues
                             if all(pow(a, size//ell, n) != 1 for ell in prime_divisors(size))]
                if p != 2 and witnesses:
                    matches.append(stage)
                    covered.append({"q": item["q"], "prime_power": n,
                                    "residues": residues, "witness": witnesses[0]})
                else:
                    unresolved.append({"q": item["q"], "prime_power": n, "residues": residues})
            if matches:
                selected.append({**item, "stages": matches})
        report[str(chunk)] = {"total_modulus_exceptions": len(rows),
            "total_local_stages": sum(len(x["stages"]) for x in rows),
            "primitive_witness_stages": covered, "unresolved_large_stages": unresolved}
        print(f"chunk {chunk}: {len(covered)} direct witnesses, {len(unresolved)} larger stages for another route")
    Path("frontier-seeds.json").write_text(json.dumps(selected, indent=2) + "\n")
    Path("frontier-selection.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
