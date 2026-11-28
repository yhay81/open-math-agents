"""Check the 95-point positive control from a solver transcript."""
from pathlib import Path
import sys

lines = Path(sys.argv[1]).read_text().splitlines()
witness, = [line.split()[1:] for line in lines if line.startswith("FOUND ")]
values = [int(entry) for entry in witness]
points = set(values)
assert len(values) == len(points) == 95
assert min(points) == 1 and max(points) == 148

counts = [sum(x % 5 == r for x in points) for r in range(5)]
assert min(counts) <= 4
progressions = [(x, y-x) for x in points for y in points if x < y
                and all(x + j*(y-x) in points for j in range(2, 6))]
assert not progressions
print(f"{len(points)} distinct points, both endpoints, {len(progressions)} six-term progressions")
print(f"Residue counts for 0, 1, 2, 3, 4 modulo 5: {counts}")
