"""Build the adjacent source tree and report exactly which installed TeX inputs were used."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
EPOCH = "1796922000"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New output directory")
    parser.add_argument("--write-lock", action="store_true", help="Create the reference TeX dependency inventory")
    parser.add_argument("--allow-different-tex", action="store_true", help="Build on another TeX installation and report the dependency differences")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    main = "w14" if (ROOT/"source/w14.tex").exists() else "w0810"
    engine = Path(shutil.which("pdflatex") or "/usr/bin/pdflatex")
    banner = subprocess.check_output([str(engine), "--version"], text=True).splitlines()[0]
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC", LANG="C.UTF-8")
    with tempfile.TemporaryDirectory(prefix="fm06-tex-") as temp:
        source = Path(temp)/"source"
        shutil.copytree(ROOT/"source", source)
        command = ["pdflatex", "-recorder", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error", main+".tex"]
        passes = []
        for i in range(1, 4):
            proc = subprocess.run(command, cwd=source, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (output/f"pass-{i}.log").write_bytes(proc.stdout)
            proc.check_returncode()
            passes.append(proc.returncode)
        used = {}
        for line in (source/(main+".fls")).read_text().splitlines():
            if not line.startswith("INPUT "):
                continue
            path = (source/line[6:]).resolve()
            if path.is_file() and not path.is_relative_to(source) and not path.is_relative_to(Path(temp)):
                used.setdefault(path.name, set()).add(digest(path))
        lock = {"engine":banner, "executable_sha256":digest(engine.resolve()), "tex_inputs":{name:sorted(hashes) for name,hashes in sorted(used.items())}}
        lockfile = ROOT/"tex-lock.json"
        pin_matches = args.write_lock or json.loads(lockfile.read_text()) == lock
        if args.write_lock:
            lockfile.write_text(json.dumps(lock,indent=2)+"\n")
        elif not pin_matches and not args.allow_different_tex:
            raise SystemExit("TeX engine or input file hashes differ from tex-lock.json. See pass logs.")
        log = (source/(main+".log")).read_text(errors="replace")
        warnings = [line for line in log.splitlines() if "Warning" in line or "Overfull" in line or "Underfull" in line]
        pdf = output/(main+".pdf")
        shutil.copyfile(source/(main+".pdf"), pdf)
        (output/"build.json").write_text(json.dumps({"command":command,"SOURCE_DATE_EPOCH":EPOCH,"FORCE_SOURCE_DATE":1,"engine":banner,"exit_codes":passes,"final_log_diagnostics":warnings,"tex_lock_matched":pin_matches,"installed_inputs":len(used),"sha256":digest(pdf)},indent=2)+"\n")
if __name__ == "__main__":
    run()
