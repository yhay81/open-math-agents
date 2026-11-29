#!/usr/bin/env sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/cyclic343.XXXXXXXX")
trap 'rm -rf "$out"' EXIT HUP INT TERM
cd "$out"
cp "$here/forbidden.txt" .
python3 "$here/geometry.py"
"${CXX:-c++}" -std=c++20 -O3 "$here/local49.cpp" -o local49
for n in 33 32 31 30 29; do ./local49 "$n"; done
for stage in profiles centers; do
    "${CXX:-c++}" -std=c++20 -O3 "$here/$stage.cpp" -o "$stage"
    "./$stage"
done
