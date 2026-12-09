#!/usr/bin/env bash
# Run from the existing prepared/pinned Lake workspace. No remote push.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
test -f lakefile.lean
grep -Fx 'leanprover/lean4:v4.35.0' lean-toolchain
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
dest="$(mktemp -d)"
trap 'rm -rf "$dest"' EXIT
cp "$src/"{RawArithmetic.lean,RawSmoke.lean} "$dest/"
lake env bash -c 'cd "$1"; lean -o RawArithmetic.olean RawArithmetic.lean; export LEAN_PATH="$PWD:${LEAN_PATH:-}"; lean RawSmoke.lean' _ "$dest"
