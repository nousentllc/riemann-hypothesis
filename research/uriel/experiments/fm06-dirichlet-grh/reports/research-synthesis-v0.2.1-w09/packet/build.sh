#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp source/*.tex "$temp/"
export SOURCE_DATE_EPOCH=1796860800 FORCE_SOURCE_DATE=1 TZ=UTC
(
 cd "$temp"
 for i in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error w09.tex > run.log || { tail -n 40 run.log; exit 1; }
 done
 if grep -E 'undefined references|undefined citations|multiply defined|Overfull|LaTeX Error|^!' w09.log; then exit 1; fi
)
mkdir -p pdf
cp "$temp/w09.pdf" pdf/FM06_W09_Sharp_Bound_v0.2.1.pdf
