#!/usr/bin/env python3
"""Build W09 from the bundled sources without overwriting the delivered PDF.

Requires a working pdflatex/TeX Live installation with the packages named in
source/preamble.tex. Existing engine configuration is inherited. This does not
run the numerical proofs or claim byte-identical PDF reproduction across fonts
or TeX versions.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import time


def main():
    root = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--engine', default='pdflatex')
    p.add_argument('--output', type=Path, default=root/'rebuild')
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.setdefault('SOURCE_DATE_EPOCH', '1796922000')
    env.setdefault('FORCE_SOURCE_DATE', '1')
    command = [args.engine, '-no-shell-escape', '-interaction=nonstopmode',
               '-halt-on-error', '-output-directory='+str(out), 'w09.tex']
    receipt = {'command': command, 'source': 'source/w09.tex', 'passes': [],
               'scope': 'Manuscript build only; no new numerical or formal verification.'}
    for number in range(1, 4):
        start = time.monotonic()
        result = subprocess.run(command, cwd=root/'source', env=env,
                                text=True, capture_output=True)
        (out/f'pass-{number}.log').write_text(result.stdout+result.stderr)
        receipt['passes'].append({'pass': number, 'exit_code': result.returncode,
                                  'seconds': time.monotonic()-start})
        if result.returncode:
            (out/'build-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
            raise SystemExit(result.returncode)
    pdf = out/'w09.pdf'
    log = (out/'w09.log').read_text(errors='replace')
    receipt['pdf_sha256'] = hashlib.sha256(pdf.read_bytes()).hexdigest()
    receipt['pdf_bytes'] = pdf.stat().st_size
    receipt['warnings_requiring_review'] = [line for line in log.splitlines()
        if any(s in line for s in ['Overfull', 'undefined', 'multiply defined', 'LaTeX Error'])]
    (out/'build-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
