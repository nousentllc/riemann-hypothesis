"""Replay the exact original chunk-4 export serially and write paired receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import time

from verify import STANDARD, read_axioms, run

MODULE = "LowerGrouped4"
LABEL = "chunk4"
PREFIX = "FM06.Lower.C4"
ROOTS = [f"{PREFIX}.{name}" for name in ("closed", "sound", "all_blocks", "row_count")]


def receipt(check):
    return json.loads(Path(f"{LABEL}-{check}.json").read_text())


def finish():
    expected = ["leanexport", MODULE, "--", *ROOTS]
    assert receipt("export")["command"] == expected
    assert all(receipt(n)["exit"] == 0 for n in ("export","leanchecker","conron"))
    assert "Lean default kernel accepts the solution" in Path(f"{LABEL}-leanchecker.log").read_text()
    strict = Path(f"{LABEL}-conron.log").read_text()
    accepted = re.search(r"accepted (\d+) declarations \(--verified\)", strict)
    assert accepted and "--verified" in receipt("conron")["command"] and "declined:" not in strict
    ax = read_axioms(MODULE+".log")
    assert all(ax[r] == STANDARD for r in ROOTS[:3]) and ax[ROOTS[3]] == set()
    path = Path(f"{LABEL}-export.log")
    with path.open("rb") as f:
        signature = hashlib.file_digest(f,"sha256").hexdigest()
    result = dict(roots=ROOTS, standard_axioms=sorted(STANDARD), bytes=path.stat().st_size,
                  sha256=signature, conron_declarations=int(accepted[1]), conron_diagnostic=None,
                  **{n:receipt(n) for n in ("export","conron","leanchecker")})
    Path(f"{LABEL}-result.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"Both independent checkers accepted {LABEL}. SHA-256 {signature}.",flush=True)


def launch(use_export=False, wait_lean=False):
    stream = f"{LABEL}-export.log"
    if not use_export:
        run(f"{LABEL}-export",1200,"leanexport",MODULE,"--",*ROOTS)
    if wait_lean:
        p = Path(f"{LABEL}-leanchecker.json")
        deadline = time.monotonic()+14400
        while not p.exists() and time.monotonic()<deadline:
            time.sleep(5)
        if not p.exists():
            raise RuntimeError("The previously started Lean replay has no receipt")
        assert receipt("leanchecker")["exit"] == 0
    else:
        run(f"{LABEL}-leanchecker",14400,"leanchecker","--from-export",stream)
    run(f"{LABEL}-conron",14400,"con-ron","--verified","--jobs=1","--progress=1000",stream)
    finish()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--await-existing-lean",action="store_true")
    args=p.parse_args()
    launch(args.await_existing_lean,args.await_existing_lean)


if __name__=="__main__":
    main()
