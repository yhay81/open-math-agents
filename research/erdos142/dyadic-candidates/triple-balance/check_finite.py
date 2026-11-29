"""Exact finite example of the fixed-size integer-count construction."""
from fractions import Fraction
from itertools import combinations
from math import comb

def progressions(points, length):
    sites = set(points)
    return {
        tuple(x + j * (y - x) for j in range(length))
        for x, y in combinations(sorted(sites), 2)
        if all(x + j * (y - x) in sites for j in range(2, length))
    }

def cell_counts(cell):
    counts = {a: set() for a in range(len(cell) + 1)}
    triples = progressions(cell, 3)
    for size in counts:
        for subset in combinations(sorted(cell), size):
            sites = set(subset)
            counts[size].add(sum(all(x in sites for x in triple) for triple in triples))
    return counts

def merge_counts(left, right):
    merged = {}
    for a, aa in left.items():
        for b, bb in right.items():
            merged.setdefault(a + b, set()).update(i + j for i in aa for j in bb)
    return merged

def main():
    # Pick a maximum ten-site cell in [0,16), breaking ties by its triple count.
    local = range(16)
    forbidden = [sum(1 << x for x in edge) for edge in progressions(local, 4)]
    best = ()
    score = (-1, -1)
    for mask in range(1 << 16):
        if mask.bit_count() < score[0] or any(mask & f == f for f in forbidden):
            continue
        cell = tuple(x for x in local if mask & (1 << x))
        value = (len(cell), len(progressions(cell, 3)))
        if value > score:
            best, score = cell, value
    n = 128
    labels = (0, 1, 3)
    blocks = [set(x + 32 * label for x in best) for label in labels]
    z = set().union(*blocks)
    assert not progressions(z, 4)
    assert progressions(z, 3) == set().union(*(progressions(b, 3) for b in blocks))
    counts = {0: {0}}
    for block in blocks:
        counts = merge_counts(counts, cell_counts(block))
    total = len(progressions(range(n), 3))
    last = 2
    for a in range(3, len(z)):
        mean = Fraction(total * comb(a, 3), comb(n, 3))
        below = mean.numerator // mean.denominator
        above = -(-mean.numerator // mean.denominator)
        if {below, above} <= counts[a]:
            last = a
        else:
            break
    assert last >= 14
    print(f'N={n}, cell={best}, size={len(z)}, T3={len(progressions(z,3))}')
    print(f'Both neighbouring integers of the exact mean occur at every size 3..{last}.')
    mean = Fraction(total * comb(last, 3), comb(n, 3))
    print(f'Last size in the initial run: H({last})={mean}, attainable counts {sorted(counts[last])}.')
    print('Every reported set is a proper subset of the same four-free container.')

if __name__ == '__main__':
    main()
