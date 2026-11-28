"""Exact enumeration of fractional AP cuts on at most six integer points.

Run `python3 verify_local_three_cuts.py` with Python 3.10 or later.
Every certificate is constructed and checked with integer arithmetic.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement
from math import gcd
from operator import and_


@lru_cache(maxsize=40000)
def determinant(rows):
    if not rows:
        return 1
    return sum(
        (-1)**j * a * determinant(tuple(row[:j] + row[j+1:] for row in rows[1:]))
        for j, a in enumerate(rows[0]) if a
    )


def masks_on_sorted_points(t):
    """Return all realizable AP masks in the lexicographic order of triples."""
    d = t - 1
    triples = list(combinations(range(t), 3))
    rows = [tuple((i <= s < j) - (j <= s < k) for s in range(d)) for i, j, k in triples]
    walls = rows + [tuple(int(i == s) for s in range(d)) for i in range(d)]
    rays = set()
    for active in combinations(walls, d-1):
        v = tuple((-1)**j * determinant(tuple(row[:j] + row[j+1:] for row in active)) for j in range(d))
        if not any(v):
            continue
        if max(v) <= 0:
            v = tuple(-x for x in v)
        if min(v) < 0:
            continue
        divisor = reduce(gcd, v)
        rays.add(tuple(x // divisor for x in v))
    zeros = {v: sum(1 << j for j, row in enumerate(rows) if sum(x*y for x,y in zip(row,v)) == 0)
             for v in rays}
    intersections = {(1 << len(rows)) - 1}
    for zero_mask in set(zeros.values()):
        intersections |= {mask & zero_mask for mask in intersections}
    feasible = set()
    for mask in intersections:
        eligible = [v for v, z in zeros.items() if (z & mask) == mask]
        if eligible and all(any(v[i] for v in eligible) for i in range(d)):
            if reduce(and_, (zeros[v] for v in eligible)) == mask:
                feasible.add(mask)
    maximal = []
    for mask in sorted(feasible, key=int.bit_count, reverse=True):
        if not any((mask & larger) == mask for larger in maximal):
            maximal.append(mask)
    return triples, len(rays), len(feasible), maximal


def maximal_independent_sets(t, edges):
    good = {z for z in range(1 << t) if not any((z & edge) == edge for edge in edges)}
    return sorted(z for z in good if all((z | (1 << i)) not in good for i in range(t) if not z & (1 << i)))


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for tail in compositions(n-x, k-1):
            yield (x,) + tail


def exact_fractional_chromatic_number(t, edges):
    independent = maximal_independent_sets(t, edges)
    members = [[i for i in range(t) if (z >> i) & 1] for z in independent]
    # A proper coloring with a palette of a colors covering every vertex
    # at least b times proves chi_f <= a/b. Nonnegative vertex weights
    # summing to a with independent-set maximum <= b prove chi_f >= a/b.
    # The three candidate values suffice only if both witnesses exist.
    for a, b in [(3, 2), (5, 3), (7, 4)]:
        dual = next((w for w in compositions(a, t) if all(sum(w[i] for i in I) <= b for I in members)), None)
        if dual is None:
            continue
        # Four bits per vertex store counts up to a <= 7. Addition of 8-b
        # sets each digit's high bit exactly when that vertex is covered >= b times.
        packed = [sum(1 << (4*i) for i in I) for I in members]
        ones = sum(1 << (4*i) for i in range(t))
        high = 8*ones
        for cols in combinations_with_replacement(range(len(independent)), a):
            count = sum(packed[j] for j in cols)
            if ((count + (8-b)*ones) & high) == high:
                # Directly recheck the reported coloring and weights.
                assert all(sum(i in members[j] for j in cols) >= b for i in range(t))
                assert sum(dual) == a and all(sum(dual[i] for i in I) <= b for I in members)
                return Fraction(a, b)
    raise AssertionError('No matching exact certificates found')


def main():
    for t in (4, 5, 6):
        triples, rays, feasible, maximal = masks_on_sorted_points(t)
        counts = Counter()
        for mask in maximal:
            edges = [sum(1 << i for i in tr) for j, tr in enumerate(triples) if (mask >> j) & 1]
            counts[exact_fractional_chromatic_number(t, edges)] += 1
        distribution = ', '.join(f'{q} x {count}' for q, count in sorted(counts.items()))
        print(f't={t}: {rays} rays, {feasible} feasible, {len(maximal)} maximal; {distribution}; kappa={1/max(counts)}')


if __name__ == '__main__':
    main()


# Five-point cut repeated on a 32-point block. Each tuple represents its reflected copy as well.
copies = [(0, 1, 22), (1, 1, 18), (8, 1, 2), (10, 1, 2), (1, 2, 11), (2, 2, 4), (5, 2, 1), (0, 3, 9), (1, 3, 7), (2, 3, 12), (3, 3, 4), (5, 3, 1), (6, 3, 4), (0, 4, 16), (1, 4, 11), (2, 4, 3), (3, 4, 1), (0, 5, 16)]
vertex_weights = [0] * 32
for start, step, count in copies:
    for position, weight in ((0,1),(2,2),(3,1),(4,2),(6,1)):
        vertex = start + step * position
        vertex_weights[vertex] += count * weight
        vertex_weights[31 - vertex] += count * weight
assert vertex_weights == [63] * 32
assert 2 * sum(count for _, _, count in copies) == 288
print('32-point certificate: 63 units of coverage at every vertex.')
