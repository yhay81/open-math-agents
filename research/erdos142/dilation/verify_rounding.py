"""Replay the finite rounding certificate; use standard Python without -O."""
import hashlib
import json
import lzma
from collections import Counter
from pathlib import Path

directory = Path(__file__).resolve().parent
certificate = json.loads((directory / "cert13_8.json").read_text())
grid = certificate["grid"]
output = certificate["output_index"]
assert (grid, output) == (786432, 1277952)
assert (certificate["lower_numerator"], certificate["lower_denominator"]) == (8595, 8594)

rows = []
balance = Counter()
for row in certificate["rows"]:
    kind, weight = row["kind"], row["weight"]
    left, right = row["left"], row["right"]
    assert type(weight) is int and weight > 0
    assert all(type(i) is int and 0 <= i <= output for i in left + right)
    if kind == "two":
        assert len(left) == 1 and len(right) == 2 and left[0] >= sum(right) + max(right)
    elif kind == "sub":
        assert len(left) == 2 and right == [sum(left)]
    else:
        assert kind == "mon" and len(left) == len(right) == 1 and left[0] >= right[0]
    rows.append((kind, weight, left, right))
    for index in left:
        balance[index] += weight
    for index in right:
        balance[index] -= weight
assert len(rows) == 39
assert {i: c for i, c in balance.items() if c} == {grid: -8595, output: 8594}

sites = sorted(set(balance) - {grid, output})
packed = (directory / "length_offsets.xz").read_bytes()
offsets = lzma.decompress(packed)
assert len(offsets) == len(sites) * grid and max(offsets) <= 9
patch = json.loads((directory / "exceptions.json").read_text())
assert patch["start_period"] == 1
exceptions = {int(r): delta for r, delta in patch["offsets_for_sorted_internal_sites"].items()}
assert len(exceptions) == 27 and all(0 <= r < grid for r in exceptions)


def cost_at(lengths):
    assert all(type(value) is int and value >= 0 for value in lengths.values())
    total = 0
    for kind, weight, left, right in rows:
        a = [lengths[i] for i in left]
        b = [lengths[i] for i in right]
        gap = sum(b) - sum(a)
        if kind == "two":
            gap += max(b) - 1
        total += weight * max(0, gap)
    return total


maximum = 0
peaks = []
zeroes = 0
for start in range(0, grid, 8192):
    residues = range(start, min(start + 8192, grid))
    # Each site owns a contiguous block of grid bytes, with offset zero encoded by 4.
    lengths = {
        site: [r * site // grid + offsets[number * grid + r] - 4 for r in residues]
        for number, site in enumerate(sites)
    }
    lengths[grid] = list(residues)
    lengths[output] = [r * output // grid for r in residues]
    assert all(min(block) >= 0 for block in lengths.values())
    losses = [0] * len(residues)
    for kind, weight, left, right in rows:
        if kind == "sub":
            triples = zip(lengths[left[0]], lengths[left[1]], lengths[right[0]])
            deficits = (z - x - y for x, y, z in triples)
        elif kind == "two":
            triples = zip(lengths[left[0]], lengths[right[0]], lengths[right[1]])
            deficits = (x + y + max(x, y) - 1 - z for z, x, y in triples)
        else:
            deficits = (x - y for x, y in zip(lengths[right[0]], lengths[left[0]]))
        for index, deficit in enumerate(deficits):
            if deficit > 0:
                losses[index] += weight * deficit

    for r, loss in zip(residues, losses):
        if r in exceptions:
            delta = exceptions[r]
            assert len(delta) == len(sites) and all(type(x) is int for x in delta)
            n = r + grid
            alternate = {site: n * site // grid + k for site, k in zip(sites, delta)}
            alternate.update({grid: n, output: n * output // grid})
            # At n=r the elementary bound is r. From n=r+grid on, either tuple works.
            loss = max(min(r, loss), min(loss, cost_at(alternate)))
        if loss > maximum:
            maximum, peaks = loss, []
        if loss == maximum:
            peaks.append(r)
        if loss == 0:
            zeroes += 1

report = {
    "maximum": maximum,
    "number_of_zeroes": zeroes,
    "first_maximizer": peaks[0],
    "number_of_maximizers": len(peaks),
    "witness_zip_bytes": len(packed),
    "witness_sha256": hashlib.sha256(packed).hexdigest(),
}
assert maximum == 96 and peaks == [155] and zeroes == 776735
assert report == json.loads((directory / "verification.json").read_text())
print(json.dumps(report, indent=2))
