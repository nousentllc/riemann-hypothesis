#!/usr/bin/env bash
set -euo pipefail

mountpoint="$PWD/volume"
image="$PWD/provider.btrfs"
mkdir "$mountpoint"

if ! command -v mkfs.btrfs >/dev/null; then
  sudo apt-get -qq update
  sudo apt-get -qq install --no-install-recommends btrfs-progs
fi
mkfs.btrfs --version
truncate -s 144G "$image"
mkfs.btrfs --nodiscard --data single --metadata single --label fm06-replay "$image"
sudo mount -t btrfs -o loop,compress-force=zstd:3,nosuid,nodev "$image" "$mountpoint"
trap 'sudo umount "$mountpoint"' EXIT
sudo chown "$(id -u):$(id -g)" "$mountpoint"
sudo btrfs filesystem usage -b "$mountpoint"
findmnt --target "$mountpoint" --output SOURCE,FSTYPE,OPTIONS
cp inputs.json full_provider.py benchmark_helpers.py "$mountpoint/"

python3 -u observe.py
