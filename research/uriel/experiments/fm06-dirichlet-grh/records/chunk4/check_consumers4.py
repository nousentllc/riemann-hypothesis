"""Compile Bach and Miller with the original chunk-4 certificate."""
import argparse
import json
from pathlib import Path

from verify import run, read_axioms, STANDARD


def native(indices):
    return {f"LLS.chunk2_ok_{i}._native.native_decide.ax_1_1" for i in indices}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--template", type=Path, required=True)
    p.add_argument("--previous", type=Path, required=True)
    args = p.parse_args()
    text = "import LowerGrouped4\n" + args.template.read_text()
    text = text.replace("namespace FM06.C11","namespace FM06.LowerFinal4").replace("end FM06.C11","end FM06.LowerFinal4")
    text = text.replace("checkChunk_sound chunk11 q","checkChunk_sound FM06.C11.chunk11 q")
    text = text.replace("#print axioms FM06.C13.","#print axioms FM06.C11.")
    text = text.replace("import Consumers13","import Consumers11")
    for index in range(4,11):
        old = f"LLS.chunk2_ok_{index} q"
        if text.count(old) != 1:
            raise ValueError(f"Expected one original field at index {index}")
        text = text.replace(old,f"FM06.Lower.C{index}.closed q")
    name = "LowerConsumers4"
    Path(name + ".lean").write_text(text)
    run(name, 2700, "lean", "-o", name + ".olean", name + ".lean")
    previous = json.loads(args.previous.read_text())
    actual = read_axioms(name + ".log")
    results = {}
    for tool in ("bach","miller"):
        before = set(previous[f"FM06.LowerFinal.{tool}"]["retained"])
        after = actual[f"FM06.LowerFinal4.{tool}"]
        assert before == STANDARD | native(range(5))
        assert after == STANDARD | native(range(4))
        assert actual[f"FM06.C11.{tool}"] == STANDARD | native(range(11))
        results[tool] = {"removed": sorted(before-after), "retained": sorted(after), "added": []}
    Path("axiom-delta4.json").write_text(json.dumps(results,indent=2)+"\n")
    print("Confirmed removal of the chunk-4 axiom from both conditional consumers.",flush=True)


if __name__ == "__main__":
    main()
