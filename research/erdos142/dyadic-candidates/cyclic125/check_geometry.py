from collections import defaultdict

p, n = 5, 125
witness = {a + 5 * b + 25 * c for a in range(4) for b in range(4) for c in range(4)}
assert len(witness) == 64
assert sum(1 << i for i in witness) == 19168086125221372181348859375
rows = {tuple(sorted((a + i * d) % n for i in range(p))) for a in range(n) for d in range(1, n)}
assert len(rows) == 7525
assert not any(witness.issuperset(e) for e in rows)
actual = defaultdict(set)
for e in rows:
    proj = tuple(sorted(x % 25 for x in e))
    if len({x % 5 for x in e}) == 5:
        actual[proj].add(e)
assert len(actual) == 250
assert {len(items) for items in actual.values()} == {25}
for a in range(25):
    for d in range(1, 25):
        if d % 5 == 0:
            continue
        raw = [a + i * d for i in range(5)]
        proj = tuple(sorted(x % 25 for x in raw))
        lifts = {
            tuple(sorted((x + 25 * (s * (x % 5) + t)) % 125 for x in raw))
            for s in range(5) for t in range(5)
        }
        assert lifts == actual[proj]
print("Verified the 64-point witness and all 250 transverse planes against all 7,525 cyclic progressions.")
