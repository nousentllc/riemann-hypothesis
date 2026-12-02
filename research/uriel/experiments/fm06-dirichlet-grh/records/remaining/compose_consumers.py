"""Replace the three remaining native branches in the verified conditional construction."""
import argparse
import hashlib
import json
from pathlib import Path

def render(source, output):
    original = source.read_text()
    old = original[:original.index("\ntheorem chunk0_original_type")].rstrip()
    prefix = "import Chunk0Consumers\n" + "".join(f"import LowerClosed{i}\n" for i in range(1,4))
    body = old[old.index("set_option exponentiation.threshold"):]
    body = body.replace("namespace FM06.Chunk0.Consumers", "namespace FM06.FinalFinite",1)
    edits = []
    for i in range(1,4):
        before = f"exact LLS.Check.checkChunk_sound LLS.chunk2_ok_{i} q (by omega) h"
        after = f"exact LLS.Check.checkChunk_sound FM06.Lower.C{i}.closed q (by omega) h"
        assert body.count(before) == 1
        body = body.replace(before, after)
        edits.append(dict(chunk=i, before=before, after=after))
    rendered = [prefix.rstrip(), body, ""]
    for i in range(1,4):
        rendered += [f"theorem field{i} : LLS.Check.checkChunk 1024 10 (2 ^ {i+16}) (2 ^ {i+17}) = true :=",
                     f"  FM06.Lower.C{i}.closed", f"#check LLS.chunk2_ok_{i}", f"#print axioms field{i}", ""]
    rendered.extend(("#check finite", "#check bach", "#check miller"))
    for theorem in ("finite", "bach", "miller"):
        rendered.extend((f"#print axioms FM06.Chunk0.Consumers.{theorem}",f"#print axioms {theorem}"))
    rendered.extend(("","end FM06.FinalFinite", ""))
    output.mkdir(parents=True, exist_ok=True)
    dest = output/"RemainingConsumers.lean"
    dest.write_text("\n".join(rendered))
    hash_ = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    delta = dict(base_sha256=hash_(source), source_sha256=hash_(dest),
                 finite_branch_substitutions=edits, unchanged_local_declarations=["bach","miller"])
    (output/"source-delta.json").write_text(json.dumps(delta,indent=2)+"\n")
    assert body[body.index("theorem bach"):]==old[old.index("theorem bach"):]


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    a=parser.parse_args()
    render(a.source,a.output)
