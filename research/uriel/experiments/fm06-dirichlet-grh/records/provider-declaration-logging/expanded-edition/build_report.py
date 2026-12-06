"""Build the expanded PDF using LuaLaTeX in a clean temporary directory."""
import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", default="lualatex")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    source = root / "FM06-Inside-One-Lean-Kernel-Call-Expanded.tex"
    output = args.output or source.with_suffix(".pdf")
    executable = shutil.which(args.engine)
    if executable is None:
        parser.error("LuaLaTeX is required; set --engine to its path.")
    engine = str(Path(executable).resolve()) if not Path(executable).is_symlink() else str(Path(executable).absolute())
    env = dict(os.environ, SOURCE_DATE_EPOCH="1796428800", FORCE_SOURCE_DATE="1", TZ="UTC")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        shutil.copy2(source, directory)
        shutil.copytree(root / "figures", directory / "figures")
        for _ in range(3):
            run = subprocess.run([engine, "-interaction=nonstopmode", "-halt-on-error", source.name],
                                 cwd=directory, env=env, capture_output=True, text=True)
            if run.returncode:
                raise SystemExit(run.stdout[-5000:])
        log = (directory / source.with_suffix(".log").name).read_text()
        errors = [line for line in log.splitlines() if any(s in line for s in
                  ("Overfull", "Missing character", "undefined references", "multiply defined", "LaTeX Warning: Reference"))]
        if errors:
            raise SystemExit("\n".join(errors))
        shutil.copy2(directory / source.with_suffix(".pdf").name, output)
        print(output)


if __name__ == "__main__":
    main()
