#!/usr/bin/env python3
"""Recompute the scale inequality and exhaustively test its input identities."""
from fractions import Fraction
from pathlib import Path


def transition(n, k, m, d, r, s):
    c = 1 - Fraction(m - 1, d)
    h = max(Fraction(1, k - 1), Fraction(d + 1 - s, d))
    return (n + (m - 1) * d) * (r - c - h * Fraction(r - 1, m)) / (m - c)


def is_free(bits, k):
    n = len(bits)
    return not any(all(bits[a + i * t] for i in range(k))
                   for t in range(1, (n - 1) // (k - 1) + 1)
                   for a in range(n - (k - 1) * t))


def check_small():
    k = 5
    extremal = [0]
    for n in range(1, 13):
        masks = [mask for mask in range(1 << n)
                 if is_free([(mask >> i) & 1 for i in range(n)], k)]
        extremal.append(max(mask.bit_count() for mask in masks))
    checks = 0
    for n in range(1, 10):
        for mask in range(1 << n):
            a = [(mask >> i) & 1 for i in range(n)]
            if not is_free(a, k):
                continue
            a_size = sum(a)
            for m, d in ((2, 3), (3, 3), (5, 6), (6, 7)):
                p = n + (m - 1) * d
                padded = a + [0] * (p - n)
                r = extremal[m]
                s = extremal[d + 1]
                c = 1 - Fraction(m - 1, d)
                h = max(Fraction(1, k - 1), Fraction(d + 1 - s, d))
                # The absolute difference t is weighted by the number of (u,v)
                # with u-v=t. Both signs have the same cyclic window sums.
                squared_sum = 0
                deficit_sum = 0
                count = d * (d + 1)
                for t in range(1, d + 1):
                    occ = [sum(padded[(x + i * t) % p] for i in range(m))
                           for x in range(p)]
                    assert max(occ) <= r and sum(occ) == m * a_size
                    mult = 2 * (d + 1 - t)
                    squared_sum += mult * sum(z * z for z in occ)
                    deficit_sum += mult * sum(z * (r - z) for z in occ)
                avg = Fraction(m * a_size, p)
                var = Fraction(squared_sum, count * p) - avg * avg
                alpha = Fraction(a_size, p)
                extra = Fraction()
                for ell in range(1, m):
                    local_num = [sum(padded[(x + ell * u) % p] for u in range(d + 1))
                                 for x in range(p)]
                    local_var = Fraction(sum(z * z for z in local_num), p * (d + 1)**2) - alpha**2
                    extra += 2 * Fraction(d + 1, d) * (m - ell) * local_var
                assert var == m * c * alpha * (1 - alpha) + extra
                e = r - c - h * Fraction(r - 1, m) - (m - c) * alpha
                assert extra <= m * alpha * e
                assert Fraction(deficit_sum, count) >= h * (r - 1) * a_size
                assert a_size <= transition(n, k, m, d, r, s)
                checks += 1
    return checks


def table_example():
    # Only three tabulated values are required: r_5(115)=67,
    # r_5(36)=25 and r_5(49)=33. For the sharper arbitrary-remainder
    # comparison below the full local OEIS B-file is used when available.
    m, d, n, r = 115, 3600, 1 << 30, 67
    path = Path(__file__).parents[2] / 'finite-upper' / 'b003004.txt'
    if path.exists():
        a = {0: 0}
        for line in path.read_text().splitlines():
            if line.strip() and not line.startswith('#'):
                j, val = map(int, line.split())
                a[j] = val
        split = lambda width: min((width // j) * v + a[width % j]
                                  for j, v in a.items() if j)
        s = split(d + 1)
        base = split(n)
        assert s == 2102 and base == 625571328
        print(f'best single block split for N ≤ {base:,}, for D+1 ≤ {s:,}')
    else:
        s = ((d + 1) // m) * r + 25
        assert (d + 1) % m == 36 and s == 2102
        assert n % m == 49 and (n // m) * r + 33 == 625571328
    result = transition(n, 5, m, d, r, s)
    assert result.numerator // result.denominator == 619752148
    print(f'N={n}, m={m}, D={d}, r={r}, s≤{s}, transition ≤ {int(result):,}')


if __name__ == '__main__':
    print(f'{check_small():,} exhaustive mask and parameter checks passed')
    table_example()
