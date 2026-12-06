"""Validate the actual axiom lists and the conditional theorem's Lean elaboration receipt."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def validate():
    run = json.loads((HERE / "total-interface.json").read_text())
    for name, field in [("TotalBachInterface.lean", "source_sha256"),
                        ("total-interface.stdout", "stdout_sha256"),
                        ("total-interface.stderr", "stderr_sha256")]:
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != run[field]:
            raise ValueError(name)
    if run["exit"] != 0 or not run["elaborated"]:
        raise ValueError("Lean elaboration did not succeed")
    roots = ["FM06.TotalInterface.sameBound", "FM06.TotalInterface.reference_of_ankeny"]
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    lines = (HERE / "total-interface.stdout").read_text().splitlines()
    for root in roots:
        if lines.count(f"'{root}' depends on axioms: [{', '.join(axioms)}]") != 1:
            raise ValueError(root)
    return {"elaboration_and_readback_verified": True, "roots": dict.fromkeys(roots, axioms),
            "scope": "Elaboration only, with a supplied Bach premise.",
            "initial_parser_observation": "The initial parser expected an empty axiom list for sameBound. Lean actually reports the three standard axioms for both roots. The original receipt and stdout are preserved."}


if __name__ == "__main__":
    print(json.dumps(validate(), indent=2))
