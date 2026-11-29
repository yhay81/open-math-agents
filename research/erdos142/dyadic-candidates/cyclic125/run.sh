#!/usr/bin/env sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/cyclic125.XXXXXXXX")
trap 'rm -rf "$out"' EXIT HUP INT TERM
cd "$out"
python3 "$here/check_geometry.py"
for stage in enumerate centers complete; do
    "${CXX:-c++}" -std=c++20 -O3 "$here/$stage.cpp" -o "$stage"
    "./$stage"
done
