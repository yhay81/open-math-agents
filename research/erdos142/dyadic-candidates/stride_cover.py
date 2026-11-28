"""Compute exact simultaneous return radii for selected strides.

Examples:
    python3 stride_cover.py 2 1 2 5
    python3 stride_cover.py 1 1 2 3
"""

import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd


def radius(degree, strides):
    speeds = [p**degree for p in strides]
    denominators = {
        d
        for x, y in combinations_with_replacement(speeds, 2)
        for d in (x + y, abs(x - y))
        if d
    }
    best, point = Fraction(), Fraction()
    for d in denominators:
        for a in range(d // 2 + 1):
            gap = min(min((a * speed) % d, (-a * speed) % d) for speed in speeds)
            if gap * best.denominator > d * best.numerator:
                best, point = Fraction(gap, d), Fraction(a, d)
    return best, point


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("strides", type=int, nargs="+")
    args = parser.parse_args()
    if args.degree < 1 or min(args.strides) < 1:
        parser.error("degree and strides must be positive")
    strides = sorted(set(args.strides))
    orders = {a for p in strides for a in range(1, p + 1) if p % a == 0}
    polynomial_degree = sum(
        sum(gcd(t, n) == 1 for t in range(1, n + 1)) for n in orders
    )
    kappa, witness = radius(args.degree, strides)
    print("strides", strides, "degree", args.degree)
    print(
        "root orders",
        sorted(orders),
        "minimum sample count",
        1 + 2 * args.degree * polynomial_degree,
    )
    print(
        "kappa",
        kappa,
        "attained at",
        witness,
        "interval width",
        (1 - kappa) / 2 ** (args.degree - 1),
    )


if __name__ == "__main__":
    main()
