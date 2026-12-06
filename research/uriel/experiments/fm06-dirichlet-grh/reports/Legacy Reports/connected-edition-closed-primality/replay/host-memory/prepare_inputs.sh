#!/bin/sh
# Prepare authenticated kernel, initial filesystem, checker and GNU time for pack_guest.py.
set -eu
dest=${1:?supply a local scratch directory}
mkdir -p "$dest"
cd "$dest"
debian=https://deb.debian.org/debian/dists/trixie/main/installer-arm64/20250803+deb13u8/images
fetch() { [ -f "$1" ] || curl --fail --location --show-error --silent "$2" -o "$1"; }
fetch kernel "$debian/netboot/debian-installer/arm64/linux"
fetch initrd.gz "$debian/netboot/debian-installer/arm64/initrd.gz"
fetch lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux_aarch64.tar.zst
fetch time.deb https://deb.debian.org/debian/pool/main/t/time/time_1.9-0.2_arm64.deb
shasum -a 256 -c <<'HASHES'
0c57da85c644612106cba32d3528151c73b752ad72eb0f20b898f677406e5e65  kernel
f4a107c98f557563d7129926a2c5314889cc5f1a2561d9a0b4eb916d749e6a1c  initrd.gz
35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726  lean.tar.zst
79ea009c4785d294ac17150e7cf5c5f32d04ab6a52f121c114770d5381e0d597  time.deb
HASHES
tar -tf lean.tar.zst > lean-files.txt
grep -E '/bin/leanchecker$|/lib/lean/[^/]*\.so$|/lib/(libc\+\+|libunwind|libgcc)[^/]*\.so(\.[0-9.]+)?$' lean-files.txt > lean-selection.txt
tar -xf lean.tar.zst -T lean-selection.txt
tar -xOf time.deb data.tar.xz > time-data.tar.xz
tar -xOf time-data.tar.xz ./usr/bin/time > gnu-time
chmod 755 gnu-time
