"""Exact support checks in the conditional fifth-moment argument."""
from itertools import combinations, permutations
from functools import reduce
from math import gcd


def primitive(row):
    g = reduce(gcd, row, 0)
    if not g:
        return tuple(row)
    sign = 1 if next(x for x in row if x) > 0 else -1
    return tuple(sign*x//g for x in row)


def row_in(dim, slots, coefficients):
    row = [0] * dim
    for index, coefficient in zip(slots, coefficients):
        row[index] = coefficient
    return primitive(row)


def orbits(dim, slots):
    return {row_in(dim, slots, c) for base in ((2, -1, -2, 1), (1, 1, -1, -1))
            for c in permutations(base)}


def prog(dim, slots):
    return {row_in(dim, slots, c) for c in permutations((1, -2, 1))}


def eliminate(first, second):
    if first[-2]*second[-1] != first[-1]*second[-2]:
        return None
    i = -1 if first[-1] else -2
    assert first[i] and second[i]
    return primitive([b*first[i]-a*second[i] for a,b in zip(first, second)])


# a,b,c,d; c,d outputs. Distinct two 3APs, or 3AP + full four-point orbit.
aps = set.union(*(prog(4,s) for s in combinations(range(4),3)))
orbs = orbits(4,range(4))
fixed_equal = (1,-1,0,0)
for r,s in list(combinations(aps,2)) + [(r,s) for r in aps for s in orbs]:
    assert eliminate(r,s) in (None, fixed_equal)

# i,a,b,c,d; c,d outputs. b is missing from the orbit and must lie
# in a 3AP with c,d. Singular intersections force (i,a,b) to be a link.
fixed_links = prog(5,(0,1,2))
found = set()
for r in prog(5,(2,3,4)):
    for s in orbits(5,(0,1,3,4)):
        row = eliminate(r,s)
        if row is not None:
            assert row in fixed_links
            found.add(row)
assert found == fixed_links
print('All singular output projections force equality or one of the three excluded links.')
