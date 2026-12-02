# Replaying the provider interface and measuring its imports

The W02 experiment targets the provider pinned by the original LLS wrapper.
The Git revision is `507a75d91d131d627b380df4e32f6e9fb21dd067`. The
Erdos985 revision is `9538edb73dc72c8fdc04b4e0df076c8930ee2fba`.
Keep the checkout of the provider separate from the compiled LLS checkout.
The expected Lean release and Mathlib commit are the ones in the
[finite reproduction guide](../REPRODUCTION.md).

## Source graph and public cache

The following Bash commands use the research edition's `records`
directory, a Git checkout containing the pinned provider commit and its
objects, and the exact Lean installation. Set `records`, `provider_repo`,
`lean_bin`, `lls_checkout` and `erdos_checkout` to their absolute paths.

```bash
interface="$records/remaining/provider-interface"
scratch="$(mktemp -d)"
rev=507a75d91d131d627b380df4e32f6e9fb21dd067
git -C "$provider_repo" show "$rev:src/Statements.lean" > "$scratch/Statements.lean"
curl --fail --location --silent --show-error \
  "https://codeload.github.com/leanprover-community/riemann-hypothesis/tar.gz/$rev" \
  --output "$scratch/provider-source.tar.gz"
python3 -B "$interface/provider_imports.py" --provider-repo "$provider_repo" \
  --archive "$scratch/provider-source.tar.gz" --lean "$lean_bin/lean" \
  --work "$scratch/graph" > "$scratch/imports.json"
python3 -B "$interface/check_provider_inputs.py" --provider-repo "$provider_repo" \
  --scratch "$scratch/cache-inputs" > "$scratch/cache-inventory.json"
```

The graph program reads the complete contents of all Lean files below
`src` and compares their Git blob IDs to the pinned tree. Lake's own
header parser supplies the direct imports. The script follows internal
imports from both wrapper roots, includes each root in its count, and
reports external direct imports separately. Duplicate imports of a module
from a single header count once. No third-party source extraction or
checkout modification is required. The cache inventory independently
compares all map entries with the pinned module manifest and downloads
two archive payloads. An offline repetition can use the retained inputs
with `--offline`. The mutable CI lookup must still resolve to the pinned
manifest for this historical comparison to pass.

## Premise identity and threshold control

```bash
python3 -B "$interface/replay_premise.py" --records "$records" \
  --lls "$lls_checkout" --bin "$lean_bin" --build "$scratch/premise" \
  --provider-statements "$scratch/Statements.lean" \
  --erdos-statement "$erdos_checkout/Erdos985/Statement.lean"
```

The driver checks the bytes of the two statement sources, compiles them
in the scratch directory, and proves equality by reflexivity and direct
transport of a hypothetical proof. The separate changed-threshold control
is expected to fail specifically at the equality proof. The positive
statements are exported together and presented to both kernels.

## Class-number import

```bash
python3 -B "$interface/replay_class_import.py" --records "$records" \
  --provider-repo "$provider_repo" --archive "$scratch/provider-source.tar.gz" \
  --headers "$scratch/graph/import-headers.jsonl" --build "$scratch/class-import" \
  --bin "$lean_bin" --lls "$lls_checkout"
```

This driver places the six exact source files and provider Lake
configuration in a fresh project. It checks all nine locked dependency
revisions against the existing LLS installation and reuses their installed
packages. It invokes the stock Lake module build, inspects the two
theorems the wrapper names, and runs both export checkers. The class-number
calculation and the proposition identity have different theorem roots.
Neither supplies a witness for Dirichlet nonvanishing.

## Original LLS import and the isolated class-number declaration

Use the LLS checkout and the LLS source tarball at revision
`649ccd812871bba1c41e7a9783ac267d4bdce574`. Set `lls_archive` to its
absolute path. The build writes ordinary Lake outputs in this checkout.

```bash
python3 -B "$interface/build_lls_root.py" --lls "$lls_checkout" --bin "$lean_bin" \
  --archive "$lls_archive" --receipts "$scratch/lls-build" --target umbrella
python3 -B "$interface/replay_class_bridge.py" --records "$records" \
  --lls "$lls_checkout" --bin "$lean_bin" --class-build "$scratch/class-import" \
  --build "$scratch/class-bridge"
```

The LLS driver checks 151 source and configuration files against the pinned
archive before and after compilation. It records the cache state, the
stock build and its final no-build check. The class-bridge driver separately
compiles the pinned `LLS.Statement2` source in its scratch directory. It
extracts the original wrapper declaration by exact byte
offsets, retains its body and records the input and generated hashes.
The new module imports only the two dependencies it uses. Its theorem
has the original type. Executing the entire original wrapper additionally
requires the provider's compiled `Main` and proof dependencies.
