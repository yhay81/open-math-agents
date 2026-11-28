"""Independent exact replay for the signed six-width LP certificate format."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from math import floor, ceil
import argparse
import json

SCALE = 100_000_000


def geometric_rows(n, h):
    half = n // 2
    for x in range(half):
        pair = (("L", x, 1), ("W", x, 1))
        yield 1, pair
        yield 0, tuple((f, t, -c) for f, t, c in pair)
    for t in range(h):
        for f in "VM":
            yield 2, (("P", t, 1), ("U", t, 1), (f, t, 2))
        for f, g in ("PV", "UM"):
            yield 0, ((f, t, -1), (g, t, -1))

    # Enumerate endpoints independently and solve the midpoint equation for t.
    for x in range(half):
        for z in range(x, half):
            t, rem = divmod(x + z, 2)
            if rem or t >= h:
                continue
            for f, g in ("LU", "LP", "WV", "WM"):
                yield 1, ((f, x, 1), (f, z, 1), (g, t, 1))
    for x in range(half):
        for z in range(h):
            # Full heights are x+u, n/2+z+u, n/2+t+u in n-scaled units.
            t, rem = divmod(n // 2 + x + z, 2)
            if rem or t >= h:
                continue
            for a, b, c in ("PWV", "PWM", "MLU", "MLP"):
                yield 1, ((a, z, 1), (b, x, 2), (c, t, 2))


def verify_one(p, n, h):
    data = json.loads((p / f"lp-upper-{n}-{h}.json").read_bytes())
    assert (data["n"], data["h"]) == (n, h)
    weights = {}
    for i, value in data["dual_numerators"]:
        assert type(i) is int and i >= 0 and i not in weights
        assert type(value) is int and value > 0
        weights[i] = value
    slack = Counter({
        (f, t): SCALE * (2 if f in "LW" else 1)
        for f in "LWPUVM"
        for t in range(n // 2 if f in "LW" else h)
    })
    cost = 0
    for i, (rhs, terms) in enumerate(geometric_rows(n, h)):
        w = weights.pop(i, 0)
        if w:
            cost += w * rhs
            for f, t, coeff in terms:
                assert (f, t) in slack
                slack[f, t] -= w * coeff
    assert not weights
    # Taking the supremum of the residual functional on the full [-1,1] box.
    bound_num = cost + sum(abs(v) for v in slack.values())
    bound_den = 4 * n * SCALE
    assert (bound_num, bound_den) == (data["upper_numerator"], data["upper_denominator"])
    return Fraction(bound_num, bound_den)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("grid", type=int)
    parser.add_argument("--coarse", type=int, help="use the verified coarse envelope to prune fine cutoffs")
    parser.add_argument("--refine", type=int, nargs="+", help="nested grids with exact sparse duals")
    args = parser.parse_args()
    n, p = args.grid, args.directory
    assert n > 0 and n % 4 == 0
    threshold = Fraction(304097, 1_000_000)
    if args.refine:
        assert not args.coarse
        bounds = [Fraction(1, 4)] + [verify_one(p, n, h) for h in range(1, n // 2 + 1)]
        for fine in args.refine:
            assert fine > n and fine % n == 0
            subdivision = fine // n
            level = []
            used = []
            for h in range(fine // 2 + 1):
                q, rem = divmod(h, subdivision)
                inherited = bounds[q]
                if rem:
                    inherited += Fraction(rem, subdivision) * (bounds[q + 1] - bounds[q])
                if h and (p / f"lp-upper-{fine}-{h}.json").is_file():
                    direct = verify_one(p, fine, h)
                    inherited = min(inherited, direct)
                    used.append(h)
                level.append(inherited)
            n, bounds = fine, level
            best = max(bounds)
            print(f"grid {n}, verified {len(used)} direct duals, global {best} = {float(best)} at {bounds.index(best)}/{n}")
        return
    if args.coarse:
        m = args.coarse
        assert 0 < m < n and m % 4 == 0
        coarse = [Fraction(1, 4)] + [verify_one(p, m, h) for h in range(1, m // 2 + 1)]
        needed = set()
        for i, (left, right) in enumerate(zip(coarse, coarse[1:])):
            if max(left, right) < threshold:
                continue
            a, b = Fraction(i, m), Fraction(i + 1, m)
            if min(left, right) < threshold:
                cross = (i + (threshold - left) / (right - left)) / m
                if left < threshold:
                    a = cross
                else:
                    b = cross
            needed.update(range(floor(n * a), ceil(n * b) + 1))
        fine = {h: verify_one(p, n, h) if h else Fraction(1, 4) for h in sorted(needed)}
        bound = max([threshold] + list(fine.values()))
        print(f"coarse {m}, necessary counts {sorted(fine)}, certified global bound {bound} = {float(bound)}")
        return
    bounds = [Fraction(1, 4)] + [verify_one(p, n, h) for h in range(1, n // 2 + 1)]
    best = max(bounds)
    cert = json.loads((p / f"global-{n}.json").read_bytes())
    assert type(cert["h_max"]) is int and 0 <= cert["h_max"] <= n // 2
    assert cert["n"] == n and bounds[cert["h_max"]] == best
    assert best == Fraction(cert["numerator"], cert["denominator"])
    print(f"validated {len(bounds)} cutoffs; maximum {best} at {bounds.index(best)}/{n}")
    threshold = Fraction(304097, 1_000_000)
    crossings = [
        (i + (threshold - left) / (right - left)) / n
        for i, (left, right) in enumerate(zip(bounds, bounds[1:]))
        if (left - threshold) * (right - threshold) < 0
    ]
    print("crossings at area 0.304097:", ", ".join(map(str, crossings)))


if __name__ == "__main__":
    main()
