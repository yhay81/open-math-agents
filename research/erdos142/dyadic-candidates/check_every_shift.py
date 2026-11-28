"""Finite regression checks for EveryShift.md, using exhaustive small cases."""
from itertools import combinations, product


def cyclic_free(xs, p):
    return all(any((x + j * d) % p not in xs for j in range(1, 4))
               for x in xs for d in range(1, p))


def integer_free(xs):
    return all(2 * y - x not in xs or 3 * y - 2 * x not in xs
               for x, y in combinations(sorted(xs), 2))


def step(r):
    t = min(r, 29 - r)
    if t in (1, 2, 4):
        return 3
    if t == 3:
        return 4
    if t in (13, 14):
        return 2
    return 1


def digits(base, allowed, m):
    return {sum(x * base ** i for i, x in enumerate(word))
            for word in product(allowed, repeat=m)}


B = {0, 1, 2, 4}
assert cyclic_free(B, 7)
assert [sum((x+h) % 7 in B for x in B) for h in range(7)] == [4]+[2]*6
for m in range(1, 6):
    C = digits(7, B, m)
    assert integer_free(C)
    assert min(sum(u+h in C for u in C) for h in range(7**(m-1))) >= 2**(m-1)

labels = sorted(digits(3, {0, 1}, 5))[:29]
assert max(labels) <= 121
assert all(2*y-x not in labels for x, y in combinations(labels, 2))

for m in (1, 2, 3):
    C = digits(7, B, m)
    W = 29 * 7**m + 84
    G = 2 * W + 1
    blocks = []
    for r in range(29):
        s = step(r)
        P = {r0+j*s for r0 in (0, r) for j in range(3)}
        assert len({v % 29 for v in P}) == len(P)
        assert cyclic_free({v % 29 for v in P}, 29)
        block = {29*u+v for u in C for v in P}
        assert integer_free(block)
        blocks.append(block)
    for d in range(1, 29 * 7**(m-1)):
        h, r = divmod(d, 29)
        s = step(r)
        pack = set()
        count = 0
        for u in sorted(C):
            if u+h not in C:
                continue
            group = {29*u+e+j*s for e in (0, d) for j in range(3)}
            assert len(group) == 6 and group <= blocks[r]
            if pack.isdisjoint(group):
                pack.update(group)
                count += 1
        assert 3*count >= 2**(m-1)
    T = {1 + G*label + x for label, block in zip(labels, blocks) for x in block}
    assert min(T) >= 1 and max(T) <= 10000*7**m
    if m <= 2:
        assert integer_free(T)
    print(f'm={m} checked {29*7**(m-1)-1} shifts across 29 blocks')
for s in (1, 2, 3):
    assert not integer_free({e+j*s for e in (0, 3) for j in range(3)})
print('all finite checks passed')
