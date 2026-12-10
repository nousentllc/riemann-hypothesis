#!/usr/bin/env bash
# Source-build a separately pinned checker. This does not rebuild its Lean proofs.
set -euo pipefail
source_dir="$(realpath "$1")"
out="$(realpath -m "$2")"
expected=27711c4d1d27fbde2db91f499705f6bb8f504dde
test "$(git -C "$source_dir" rev-parse HEAD)" = "$expected"
git -C "$source_dir" diff HEAD --exit-code
test "$(git -C "$source_dir" hash-object Cargo.lock)" = e64f98d8f6a9e09f9e7d7949241783b7b81090af
mkdir -p "$out/bin" "$out/con-ron-source"
rustc --version --verbose > "$out/rustc-version.txt"
cargo --version --verbose > "$out/cargo-version.txt"
cp "$source_dir/Cargo.toml" "$source_dir/Cargo.lock" "$source_dir/README.md" "$out/con-ron-source/"
printf '%s\n' "$expected" > "$out/con-ron-source/commit.txt"
cd "$source_dir"
/usr/bin/time -v -o "$out/con-ron-build.time" \
  timeout --signal=TERM --kill-after=15s 900s \
  env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true \
  cargo build --locked --release --package con-ron --bin con-ron --jobs 2 \
  2>&1 | tee "$out/con-ron-build.log"
cp target/release/con-ron "$out/bin/con-ron-source-built"
"$out/bin/con-ron-source-built" --help > "$out/con-ron-help.txt" 2>&1
(cd "$out" && sha256sum bin/con-ron-source-built con-ron-source/* > con-ron-build.sha256)
