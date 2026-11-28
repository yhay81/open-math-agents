"""Exact vertical-slab cover for the sum of the optimal signed polygon with itself.

All geometry is in Q(sqrt(2)); the proof uses only convex hulls, vertical slices,
and affine interpolation. Run from any path with Python 3.
"""

from dataclasses import dataclass
from fractions import Fraction as Fr
from functools import total_ordering
from itertools import combinations_with_replacement


@total_ordering
@dataclass(frozen=True, slots=True)
class Q:
    a: Fr = Fr(0)
    b: Fr = Fr(0)

    def __add__(x, y):
        if not isinstance(y, Q):
            return Q(x.a + y, x.b)
        return Q(x.a + y.a, x.b + y.b)

    __radd__ = __add__

    def __neg__(x):
        return Q(-x.a, -x.b)

    def __sub__(x, y):
        return x + -y

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if not isinstance(y, Q):
            return Q(x.a * y, x.b * y)
        return Q(x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a)

    __rmul__ = __mul__

    def __truediv__(x, y):
        if not isinstance(y, Q):
            return Q(x.a / y, x.b / y)
        return (x * Q(y.a, -y.b)) / (y.a * y.a - 2 * y.b * y.b)

    def __rtruediv__(x, y):
        return Q(Fr(y)) / x

    def __lt__(x, y):
        z = x - y
        if z.a >= 0 and z.b >= 0:
            return False
        if z.a < 0 and z.b <= 0 or z.a == 0:
            return True
        if z.a < 0:
            return z.a * z.a > 2 * z.b * z.b
        return z.a * z.a < 2 * z.b * z.b

    def __float__(x):
        return float(x.a) + 2**0.5 * float(x.b)


o = Q()
one = Q(Fr(1))
half = one / 2
root = Q(Fr(0), Fr(1))
h = root / 3
b = 1 / (2 * h)
R = 2 * (1 + h) / 7
G = R / 2
V = (3 - 4 * h) / 7
J = (10 * h - 4) / 7
U = (J + V) / 2


def arcs(upper, u):
    r = b * (1 - R) * u
    l = half - b * R + b * R * u
    if not upper:
        return ((-min(l, half - r), r),)
    f = b * max(U - u, o)
    g = b * max(G - u, o)
    v = b * max(V - u, o) / 2
    return ((r, half - l - max(f, v)), (r - half + g, -l - v))


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def hull(vertices):
    pts = sorted(set(vertices))

    def chain(seq):
        result = []
        for p in seq:
            while len(result) >= 2 and cross(result[-2], result[-1], p) <= o:
                result.pop()
            result.append(p)
        return result

    return chain(pts)[:-1] + chain(reversed(pts))[:-1]


def polygon_cells():
    cells = []
    for upper, cuts in [(False, [o, R, half]), (True, sorted((o, J, U, V, G, R)))]:
        for a, z in zip(cuts, cuts[1:]):
            for (al, ah), (zl, zh) in zip(arcs(upper, a), arcs(upper, z)):
                x = a + half if upper else a
                y = z + half if upper else z
                if al < ah or zl < zh:
                    cells.append(hull([(x, al), (x, ah), (y, zl), (y, zh)]))
    return cells


def vertical(poly):
    edges = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        if p[0] == q[0]:
            continue
        m = (q[1] - p[1]) / (q[0] - p[0])
        c = p[1] - m * p[0]
        edges.append((min(p[0], q[0]), max(p[0], q[0]), m, c))
    return edges


def eval_line(line, x):
    return line[0] * x + line[1]


def inside_edge(line1, line2, x):
    return eval_line(line2, x) - eval_line(line1, x)


def certify(bands, l, r, nodes):
    mid = (l + r) / 2
    chain = []
    frontier = (o, o)
    bottom = o
    while bottom < one:
        choices = [
            pair
            for pair in bands
            if eval_line(pair[0], mid) <= bottom and bottom < eval_line(pair[1], mid)
        ]
        if not choices:
            raise ValueError(f"uncovered cell at {float(mid)}, y={float(bottom)}")
        lo, hi = max(choices, key=lambda pair: eval_line(pair[1], mid))
        chain.append((lo, frontier))
        frontier = hi
        bottom = eval_line(hi, mid)
    chain.append(((o, one), frontier))
    left, right = l, r
    for low, high in chain:
        v = inside_edge(low, high, l)
        w = inside_edge(low, high, r)
        if v < o or w < o:
            hit = l + (r - l) * (-v / (w - v))
            if v < o:
                left = max(left, hit)
            if w < o:
                right = min(right, hit)
    assert left <= mid <= right
    if left < right:
        nodes.append((left, right, len(chain) - 1))
    if l < left:
        certify(bands, l, left, nodes)
    if right < r:
        certify(bands, right, r, nodes)


def main():
    cells = polygon_cells()
    polys = []
    area = o
    for p in cells:
        area += sum(x * v - y * u for (x, y), (u, v) in zip(p, p[1:] + p[:1])) / 2
    assert area == (17 - 6 * root) / 28
    for p, q in combinations_with_replacement(cells, 2):
        poly = hull([(x + u, y + v) for x, y in p for u, v in q])
        for ox in [0, -1]:
            for oy in [0, 1]:
                t = [(x + ox, y + oy) for x, y in poly]
                if (
                    max(x for x, y in t) <= o
                    or min(x for x, y in t) >= one
                    or max(y for x, y in t) < o
                    or min(y for x, y in t) > one
                ):
                    continue
                polys.append(t)
    breaks = sorted({o, one} | {x for p in polys for x, y in p if o < x < one})
    families = [vertical(poly) for poly in polys]
    nodes = []
    for left, right in zip(breaks, breaks[1:]):
        mid = (left + right) / 2
        bands = []
        for edges in families:
            hit = [(m, c) for a, b, m, c in edges if a < mid < b]
            if not hit:
                continue
            assert len(hit) == 2
            bands.append(sorted(hit, key=lambda line: eval_line(line, mid)))
        certify(bands, left, right, nodes)
    # Each closed slice chain covers every y in [0,1] at every height in its slab.
    nodes.sort()
    assert nodes[0][0] == o and nodes[-1][1] == one
    assert all(r == l for (_, r, _), (l, _, _) in zip(nodes, nodes[1:]))
    print(
        f"Exact area verified. Cells {len(cells)}, translated Minkowski polygons {len(polys)}, slabs {len(breaks) - 1}, certified subslabs {len(nodes)}, maximum cover size {max(k for l, r, k in nodes)}."
    )
    print("Conclusion: the closure of the projected sumset is the entire 2-torus.")


if __name__ == "__main__":
    main()
