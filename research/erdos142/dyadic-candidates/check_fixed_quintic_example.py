"""Direct finite test for prescribed-size fifth moments. NumPy is used only for spectra."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

import numpy as np


def bitmask(points):
    return sum(1 << point for point in points)


def fifth_shadows(prime):
    vertices = range(prime)
    forbidden = {
        triple for triple in combinations(vertices, 3)
        if any((sum(triple) - 3*point) % prime == 0 for point in triple)
    }
    orbit_counts = {}
    for quad in combinations(vertices, 4):
        if any(triple in forbidden for triple in combinations(quad, 3)):
            continue
        orbit_counts[quad] = sum(
            int((2*a-b-2*c+d) % prime == 0) + int((a+b-c-d) % prime == 0)
            for a,b,c,d in permutations(quad)
        )
    shadows = [defaultdict(int) for _ in range(6)]
    for group in combinations(vertices, 5):
        quads = list(combinations(group, 4))
        if all(quad in orbit_counts for quad in quads):
            shadows[5][bitmask(group)] = 32 + sum(orbit_counts[quad] for quad in quads)
    for degree in range(4, -1, -1):
        for support, weight in shadows[degree+1].items():
            remaining = support
            while remaining:
                point = remaining & -remaining
                remaining -= point
                shadows[degree][support-point] += weight
        for support, total in shadows[degree].items():
            assert total % (5-degree) == 0
            shadows[degree][support] = total // (5-degree)
    return shadows, forbidden


def verify(prime, size, shadows, forbidden):
    moments = {
        support: Fraction(weight * comb(size, degree), shadows[0][0] * comb(5, degree))
        for degree, table in enumerate(shadows)
        for support, weight in table.items()
    }
    for degree, table in enumerate(shadows[:5]):
        for support in table:
            extensions = (support | (1 << v) for v in range(prime) if not support & (1 << v))
            assert sum(moments.get(e, 0) for e in extensions) == (size-degree)*moments[support]
    y = {support: float(value) for support, value in moments.items()}
    def value(mode, support):
        mu = y.get(support, 0.)
        if mode == 'global':
            return mu
        if mode == 'positive':
            return y.get(support | 1, 0.) / y[1]
        if mode == 'negative':
            return (mu - y.get(support | 1, 0.)) / (1-y[1])
        return 2*mu - sum(y.get(support | bit, 0.) for bit in (1, 2, 4))
    for mode in ('global', 'positive', 'negative', 'edge'):
        vertices = range(1, prime) if mode in ('positive', 'negative') else range(prime)
        pairs = (pair for pair in combinations(vertices, 2)
                 if mode != 'positive' or (0, *pair) not in forbidden)
        basis = [0] + [1 << v for v in vertices] + [bitmask(pair) for pair in pairs]
        gram = np.array([[value(mode, a | b) for b in basis] for a in basis])
        eigenvalues = np.linalg.eigvalsh(gram)
        count = np.count_nonzero(eigenvalues < -1e-9)
        expected = int(size == 7 and mode == 'positive')
        assert count == expected, (size, mode, count, eigenvalues[0])
        print(prime, size, mode, 'negative', count, 'first', eigenvalues[0],
              'smallest positive', min(eigenvalues[eigenvalues > 1e-8]))


if __name__ == '__main__':
    p = 31
    tables, excluded = fifth_shadows(p)
    for d in (6, 7):
        verify(p, d, tables, excluded)
