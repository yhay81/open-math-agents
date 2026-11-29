#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
solver=$(command -v "${CADICAL:-cadical}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cube125-all-orbits.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp "$here"/*.py "$tmp/"
cd "$tmp"
"${CXX:-c++}" -std=c++20 -O3 "$here/cover_orbits.cpp" -o orbits
"${CXX:-c++}" -std=c++20 -O3 "$here/geometry_catalog.cpp" -o geometry
./orbits > orbits.tsv
./geometry > tables.tsv
python3 replay_orbits.py "$solver" > verification.txt
test "$(wc -l < verification.txt)" -eq 1460
echo "All 1,460 orbits proved impossible."
