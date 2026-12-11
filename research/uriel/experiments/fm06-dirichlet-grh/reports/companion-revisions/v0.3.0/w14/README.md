# From Enumeration to Certification

**Scalable formal verification of finite arithmetic obstructions**  
Justin Candler · Nous Enterprises LLC · ORCID 0009-0000-8579-5495  
Version 0.3.0 · 10 December 2026 · Review edition

This is the full W14 research manuscript, revised from the 26-page version 0.2.0 to a 30-page current study. It is distinct from the shorter record-table, Miller-cutoff and exporter correction reports. The substantive claims are reconciled against accepted candidate checkpoint `c5ae4447953ae134066a84fc8ae36ff696061cf8`. This revision makes no new publication deposit.

## Principal result and scope

The accepted finite proof supplies a natural generating cutoff `y <= 2 (log n)^2 / (log 3)^2` for every natural modulus `3 <= n <= 10,000,000`, with strict inequality above three. The actual complete hundred-batch odd-conductor proof is consumed by the finite adapter, together with quadratic and small-band results. This is a sufficient generating bound, not an exact calculation of every least cutoff.

The numerical strict-record census contains 24 records through `100,000,000,000`. Its first nineteen pairs agree exactly with the published billion-domain correction. The formally accepted exact-record reference reaches 63. Neither result changes the formal domain of the ten-million sufficient-bound proof.

The actual global composition consumes the finite and tail inputs and a precise GRH-to-LLS bridge. It retains all twelve middle exclusions and the precise Dirichlet nonvanishing hypothesis. The expanded explicit-formula packet has accepted 32 named roots across twelve modules, including the earlier eleven-root core; it does not supply the twelve middle exclusions. Independent replay of the new ten-million, analytic and global proofs remains open.

## Contents

- `pdf/FM06_W14_Certified_Computation_v0.3.0.pdf`: complete manuscript.
- `source/w14.tex`: main exposition; current results, exact middle premises, tables, bibliography and disclosure are separate TeX inputs.
- `CLAIM-LEDGER.md`: current claims, evidence classes and remaining work.
- `SOURCE-MANIFEST.md`: pins, historical versus fresh evidence, and access limitations.
- `evidence/accepted-2026-12-10/`: thirteen selected byte-identical source/receipt copies, with immutable URLs, Git blobs, byte lengths and SHA-256 identities.
- `checks/odd_rank_stress.cpp`: unchanged version 0.2.0 differential arithmetic implementation.
- `evidence/odd-rank-stress.json`: original bounded result; `evidence/revision-v0.3.0/` contains the fresh same-code result and execution receipt.
- `evidence/stage-b2-trials.csv`: all 36 historical trial transcriptions, including eight reference timeouts.
- `evidence/records-through-1e11.csv` and `records-through-1e9-published.csv`: larger numerical record list and separately published prefix.
- `evidence/middle-premises.csv`: exact decimal-rational intervals and cutoffs from the formal interface. All twelve generation assertions remain open.
- `evidence/related-exporter/`: selected receipts supporting the short related-methods discussion. The full exporter evidence and new checker are in the accompanying common revision bundle.
- `provenance/v0.2.0/`: selected baseline inputs, retained for lineage rather than current claim authority.

## Reproduce the bounded arithmetic experiment

Requirements: a C++17 compiler, Python 3.11 or newer, and assertions enabled. Do not pass `-DNDEBUG`.

```sh
mkdir -p tmp/reproduce
g++ -O3 -std=c++17 checks/odd_rank_stress.cpp -o tmp/reproduce/odd_rank_stress
tmp/reproduce/odd_rank_stress > tmp/reproduce/odd-rank-stress.json
python3 -c 'import json; from pathlib import Path; assert json.loads(Path("tmp/reproduce/odd-rank-stress.json").read_text()) == json.loads(Path("evidence/odd-rank-stress.json").read_text()); print("Arithmetic result matches")'
python3 -B checks/check_w14_revision.py
```

The recorded fresh run checks 82,020 order/cutoff pairs, 81,903 full witnesses, 117 genuine deficiencies, zero differential disagreements, 22,899 small-band moduli and two rejected corrupted witnesses. The direct subgroup and coordinate routes are different algorithms but share factorization and prime-enumeration helpers. Repeating this program is same-code reproduction, not a third implementation or external replication.

The consistency audit checks copied Git identities, accepted-source hashes, the actual finite/global interfaces, replay boundaries, benchmark groups and medians, the record prefix, the exact middle-table transcription and twelve rational endpoint comparisons, and equality of historical and fresh arithmetic output. It neither executes Lean nor proves completeness of the large historical campaigns. Source inspection and receipt consistency are not new kernel verdicts.

## Build the manuscript

A standard TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, `booktabs`, `tabularx`, `longtable`, `microtype`, `xurl`, `hyperref`, `fancyhdr` and `caption` is sufficient.

```sh
mkdir -p tmp/build
cd source
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=../tmp/build w14.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=../tmp/build w14.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=../tmp/build w14.tex
```

The result is `tmp/build/w14.pdf`. Builds depend on the TeX distribution; equal mathematical content does not imply byte-identical PDF output across installations. The supplied PDF was built with shell escape disabled and checked by page rendering. Temporary files and executables are excluded from the delivered source package.

## Reproduction boundaries

The selected finite result archive is 744,955 bytes; its accepted dependency set represents 89,461,723,864 logical import bytes. The receipt copies here are not that full import closure. Pinned repository reports identify preserved producer modules, recovery routes and archived artifacts. Recompiling only the copied Lean interfaces cannot reproduce their dependencies.

The original finite assembly's mathematical step and upload passed before cleanup failed. Its overall workflow remains failure. The later precise-GRH global join has a terminal accepted readback. Stage B2 remains incomplete despite all eighteen optimized trials passing. The million-domain replay attempt timed out without terminal acceptance; the later two-root replay covers only tail arithmetic and impossibility of strictness at three.

A larger formal record certificate, independent replay of the new accepted proofs, and specialist review remain substantive work. This revision is a current research manuscript with those boundaries explicit.
