#!/usr/bin/env bash
set -euo pipefail

test "${RUNNER_ENVIRONMENT:-}" = github-hosted
test "$PWD" = "$RUNNER_TEMP/fm06-provider-output-only"

df --output=avail -B1 .
# These SDKs are unused by the replay. This job runs on a disposable hosted VM.
for sdk in /usr/local/lib/android /usr/share/dotnet /opt/ghc /usr/local/.ghcup; do
  if [[ -d "$sdk" && ! -L "$sdk" ]]; then
    sudo du -sxB1 -- "$sdk"
    sudo rm -rf --one-file-system -- "$sdk"
  fi
done
df --output=avail -B1 .

mountpoint="$PWD/proof-storage"
image="$PWD/provider.btrfs"
mkdir "$mountpoint" volume
if ! command -v mkfs.btrfs >/dev/null; then
  sudo apt-get -qq update
  sudo apt-get -qq install --no-install-recommends btrfs-progs
fi
mkfs.btrfs --version
truncate -s 100G "$image"
mkfs.btrfs --nodiscard --data single --metadata single --label fm06-output "$image"
sudo mount -t btrfs -o loop,compress-force=zstd:3,nosuid,nodev,noatime "$image" "$mountpoint"
trap 'sudo umount "$mountpoint"' EXIT
sudo chown "$(id -u):$(id -g)" "$mountpoint"
findmnt --target volume --output SOURCE,FSTYPE,OPTIONS
findmnt --target "$mountpoint" --output SOURCE,FSTYPE,OPTIONS
cp inputs.json full_provider.py benchmark_helpers.py volume/
ln -s "$mountpoint/provider.ndjson" volume/provider.ndjson
python3 -u observe.py
