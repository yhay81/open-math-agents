"""Verify the exact seven-index upper cover of a 64-point interval."""

from collections import Counter
import json
from itertools import combinations
from pathlib import Path

pattern = {0: 1, 2: 1, 3: 1, 4: 2, 5: 1, 6: 1, 8: 1}
for size in range(len(pattern) + 1):
    for subset in combinations(pattern, size):
        if any(x + z == 2*y for x, y, z in combinations(subset, 3)):
            continue
        assert sum(pattern[x] for x in subset) <= 4

certificate = json.loads(Path(__file__).with_name('tiling7-64.json').read_text())
weights = Counter()
right_side = 0
for start, step, multiplicity in certificate['copies']:
    assert step > 0 and multiplicity > 0
    for index, weight in pattern.items():
        weights[start + step*index] += weight*multiplicity
    right_side += 4*multiplicity
assert set(weights) == set(range(64))
assert set(weights.values()) == {certificate['denominator']}
assert right_side == 32*certificate['denominator']
print('Verified', len(certificate['copies']), 'weighted copies and all 64 coordinates.')
