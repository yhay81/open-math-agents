"""Exact area polynomials for the canonical angular + seam erosion.

The active combinatorial regime is that of a positive infinitesimal eps. All
polygon coordinates and intersection positions are affine in eps, with exact
coefficients in Q(sqrt(2)). The integration retains the full quadratic term of each slab area.
"""

from dataclasses import dataclass
from functools import total_ordering, lru_cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from signed_sumset_exact import Q, o, one, half, b, R, G, V, J, U, arcs


@total_ordering
@dataclass(frozen=True, slots=True)
class Jet:
    a: Q = o
    b: Q = o

    def __lt__(self, other):
        order = (self.a, self.b) < (other.a, other.b)
        # Since the compared expressions are affine, agreement at a positive
        # endpoint certifies the same order throughout the intervening interval.
        if self.b != other.b:
            actual = (self.a - other.a) + (self.b - other.b) * Fraction(1, 1000000)
            if actual == o:
                return order
            assert (actual < o) == order, (
                "reference erosion exceeds a combinatorial breakpoint"
            )
        return order

    def __add__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.a + other, self.b)
        return Jet(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Jet(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.a * other, self.b * other)
        return Jet(self.a * other.a, self.a * other.b + self.b * other.a)

    def __truediv__(self, other):
        return Jet(self.a / other, self.b / other)


zero = Jet()
unit = Jet(one)
eps = Jet(o, one)


@dataclass(frozen=True, slots=True)
class Line:
    slope: Q
    offset: Jet

    def value(self, x):
        return x * self.slope + self.offset


@lru_cache(maxsize=None)
def crossing(l1, l2):
    if l1.slope == l2.slope:
        return None
    return (l2.offset - l1.offset) / (l1.slope - l2.slope)


def cells():
    for upper, original, ends in [
        (False, [o, R, half], [zero, Jet(R), Jet(half) - eps]),
        (
            True,
            [o, J, U, V, G, R],
            [eps, Jet(J), Jet(U), Jet(V), Jet(G), Jet(R) - eps * (2 / b)],
        ),
    ]:
        for a, z, x, y in zip(original, original[1:], ends, ends[1:]):
            for (lo1, hi1), (lo2, hi2) in zip(arcs(upper, a), arcs(upper, z)):
                shift = half if upper else o
                lm = (lo2 - lo1) / (z - a)
                hm = (hi2 - hi1) / (z - a)
                low = Line(lm, Jet(lo1 - lm * (a + shift)) + eps)
                high = Line(hm, Jet(hi1 - hm * (a + shift)) - eps)
                yield (x + shift, y + shift, low, high)


def minkowski(cell1, cell2):
    a, bottom, lo, hi = cell1
    c, top, ll, hh = cell2
    xs = sorted({a + c, a + top, bottom + c, bottom + top})
    for x, z in zip(xs, xs[1:]):
        t = (x + z) / 2

        def extreme(first, second, low):
            # u = argmin (or argmax) (slope1-slope2)u, with u in the first cell.
            choose_left = (first.slope >= second.slope) == low
            if choose_left:
                slope, intercept = (o, a) if a > t - top else (one, -top)
            else:
                slope, intercept = (o, bottom) if bottom < t - c else (one, -c)
            delta = first.slope - second.slope
            return Line(
                second.slope + delta * slope,
                first.offset + second.offset + intercept * delta,
            )

        yield (x, z, extreme(lo, ll, True), extreme(hi, hh, False))


def translated_pieces():
    for first, second in combinations_with_replacement(cells(), 2):
        for x, z, l, h in minkowski(first, second):
            for dx in [o, -one]:
                a = max(zero, x + dx)
                b = min(unit, z + dx)
                if a >= b:
                    continue
                for dy in [o, one]:
                    lo = Line(l.slope, l.offset + dy - l.slope * dx)
                    hi = Line(h.slope, h.offset + dy - h.slope * dx)
                    if (
                        max(hi.value(a), hi.value(b)) <= zero
                        or min(lo.value(a), lo.value(b)) >= unit
                    ):
                        continue
                    yield (a, b, lo, hi)


def gap(bands, x):
    intervals = sorted(
        (max(zero, lo.value(x)), min(unit, hi.value(x))) for lo, hi in bands
    )
    right = zero
    total = zero
    for l, h in intervals:
        if h <= right or h <= l:
            continue
        if l > right:
            total += l - right
        right = h
    return total + unit - right


def main():
    patches = list(cells())
    area = zero
    area2 = o
    for a, b, lo, hi in patches:
        mid = (a + b) / 2
        width = hi.value(mid) - lo.value(mid)
        area += (b - a) * width
        area2 += (b - a).b * width.b
    pieces = list(translated_pieces())
    coarse = sorted({a for a, b, lo, hi in pieces} | {b for a, b, lo, hi in pieces})
    assert coarse[0] == zero and coarse[-1] == unit
    total = zero
    total2 = o
    count = 0
    constant = [Line(o, zero), Line(o, unit)]
    for a, b in zip(coarse, coarse[1:]):
        middle = (a + b) / 2
        bands = list({(lo, hi) for x, y, lo, hi in pieces if x < middle < y})
        endpoints = set(constant) | {v for pair in bands for v in pair}
        cuts = {a, b}
        for l, h in combinations(endpoints, 2):
            t = crossing(l, h)
            if t is not None and a < t < b:
                cuts.add(t)
        cuts = sorted(cuts)
        for x, z in zip(cuts, cuts[1:]):
            height = gap(bands, (x + z) / 2)
            total += (z - x) * height
            total2 += (z - x).b * height.b
            count += 1
    assert total.a == o
    print("coarse slabs", len(coarse) - 1, "final slabs", count)
    print("block area =", area.a, "+", area.b, "epsilon + O(epsilon^2)")
    print("vacant area =", total.a, "+", total.b, "epsilon + O(epsilon^2)")
    print("quadratic coefficients for block area and vacant area:", area2, total2)
    print("valid on 0 < epsilon < 1/1000000")
    print("ratio", total.b / (-area.b), float(total.b / (-area.b)))
    assert o < total.b < -area.b
    assert area.b + total.b + (area2 + total2) * Fraction(1, 1000000) < o


if __name__ == "__main__":
    main()
