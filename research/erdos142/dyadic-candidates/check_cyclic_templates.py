"""Verify the cyclic mask and its short triple witnesses without a solver."""
from math import isqrt
from cyclic_template_data import MODULUS, SITES


def verify(p, sites):
    assert p >= 5 and all(p % d for d in range(2, isqrt(p) + 1))
    points = set(sites)
    assert len(points) == len(sites) and all(0 <= x < p for x in points)
    for x in sites:
        for y in sites:
            if x != y and (2 * y - x) % p in points:
                assert (3 * y - 2 * x) % p not in points, (x, y)

    witnesses = [0] * p
    common = [None] * p
    for s in range(1, 5):
        starts = [x for x in sites if x + s in points and x + 2 * s in points]
        for x in starts:
            for y in starts:
                d = (y - x) % p
                union = {x, x + s, x + 2 * s, y, y + s, y + 2 * s}
                if d and len(union) != 6:
                    continue
                witnesses[d] += 1
                if common[d] is None:
                    common[d] = union
                elif common[d]:
                    common[d].intersection_update(union)
    assert min(witnesses) > 0
    required = set().union(*common)
    spare = sorted(points - required)
    assert spare
    return len(points), min(witnesses), sum(witnesses), spare[0], len(spare)


if __name__ == '__main__':
    n, count, total, reserve, choices = verify(MODULUS, SITES)
    print(f'modulus {MODULUS}, {n} sites, all nonconstant cyclic four-term progressions excluded')
    print(f'{total} witnesses, minimum {count} per shift; nonzero shifts use six distinct sites')
    print(f'{choices} individually removable sites; reserving site {reserve} preserves every shift')
