"""Offline integrity and scope checks for the extracted monograph package."""
from pathlib import Path
import hashlib, csv, json, re
ROOT=Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    expected={}
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        h,name=line.split("  ",1)
        path=ROOT/name
        assert path.is_file() and digest(path)==h, name
        expected[name]=h
    samples=json.loads((ROOT/"figures/input-sha256.json").read_text())
    assert all(digest(ROOT/"evidence"/p)==h for p,h in samples.items())
    jobs=list(csv.DictReader((ROOT/"linux-run-inventory.csv").open()))
    assert len(jobs)==16 and sum(j["checker_verdicts"]=="both accepted" for j in jobs)==10
    for j in jobs:
        assert digest(ROOT/"evidence"/j["log"])==j["log_sha256"],j["case"]
    audit=json.loads((ROOT/"edition-verification.json").read_text())
    stem="FM06-The-Finite-Proof-and-the-Open-Premise"
    assert audit["pdf_sha256"]==digest(ROOT/(stem+".pdf"))
    assert audit["tex_sha256"]==digest(ROOT/(stem+".tex"))
    data=(ROOT/(stem+".tex")).read_text()
    topics=list(csv.DictReader((ROOT/"coverage.csv").open()))
    assert len(topics)==94 and sum(bool(x["public_section"]) for x in topics)==90
    chapter=None
    by_case={}
    for label in re.findall(r'\\label\{((?:ch|case):[^}]+)\}',data):
        if label.startswith("ch:"):
            chapter=label
        else:
            assert label not in by_case
            by_case[label]=chapter
    assert by_case=={x["new_case_label"]:x["new_chapter_label"] for x in topics}
    hist=json.loads((ROOT/"legacy-editions.json").read_text())
    for label,r in hist.items():
        for field in ("pdf","source"):
            file=ROOT/"legacy"/label/Path(r[field]).name
            assert digest(file)==r["tex_sha256" if field=="source" else "pdf_sha256"]
    print(f"{len(expected)} package members verified; 94 source cases, 16 Linux attempts and all three preserved editions matched")
if __name__=="__main__":main()
