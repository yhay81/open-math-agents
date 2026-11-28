"""Replay a two-block doubling certificate with exact integer arithmetic."""
import json
from collections import Counter
from pathlib import Path

data = json.loads(Path(__file__).with_name("cert54.json").read_text())
grid = data["grid"]
balance = Counter()
for row in data["rows"]:
    left, right, weight = row["left"], row["right"], row["weight"]
    assert type(weight) is int and weight > 0
    assert all(type(i) is int and 0 <= i <= 2 * grid for i in left + right)
    if row["kind"] == "sub":
        assert len(left) == 2 and right == [grid] and sum(left) == grid
    else:
        assert row["kind"] == "two" and len(right) == 2
        assert left == [sum(right) + max(right)]
    for i in left:
        balance[i] += weight
    for i in right:
        balance[i] -= weight

nonzero = {i: coefficient for i, coefficient in balance.items() if coefficient}
expected = {grid: -data["lower_numerator"], 2*grid: data["lower_denominator"]}
assert nonzero == expected == {54: -160, 108: 137}
print(f"{len(data['rows'])} exact weighted inequalities give 137 R(2n) >= 160 R(n)")
