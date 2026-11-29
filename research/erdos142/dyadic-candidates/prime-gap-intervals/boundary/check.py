"""Check the integer window inequalities and finite constructions in README.md."""
from itertools import combinations
from math import isqrt


def least_factor(n):
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return d
    return n


def parameters(k):
    p = max(n for n in range(2, k + 1) if least_factor(n) == n)
    g = k - p
    if g < 2:
        return None
    d = max(least_factor(n) for n in range(p + 1, k + 1))
    return (p, g, d) if p >= 2 * d * g else None


def first_unhit(k, n, holes):
    assert all(1 <= x <= n for x in holes)
    ordered = sorted(holes)
    for step in range(1, (n - 1) // (k - 1) + 1):
        # Virtual endpoints immediately before and after each residue class.
        previous = [r - step if r else 0 for r in range(step)]
        for x in ordered:
            r = x % step
            if x - previous[r] > k * step:
                return previous[r] + step, step
            previous[r] = x
        for x in previous:
            if x + k * step <= n:
                return x + step, step
    return None


def literal_unhit(k, n, holes):
    return next(((a, d) for d in range(1, (n - 1) // (k - 1) + 1)
                 for a in range(1, n - (k - 1) * d + 1)
                 if all(a + j * d not in holes for j in range(k))), None)


def check_windows(D, H, boundary):
    # j numbers the left member of the adjacent hole pair from 1.
    def B(x):
        return x if x <= D else 2

    for d in range(2, D + 1):
        for j in range(1, H - 1):
            starts = range(max(1, j + 2 - d), min(j, H - d) + 1)
            best = min(B(i - 1) + B(H - i - d) for i in starts)
            if boundary:
                assert best <= D - d + 4
            else:
                assert d - 2 + best <= 2 * D


def check():
    cases = 0
    tested = 0
    for k in range(9, 151):
        spec = parameters(k)
        if spec is None:
            continue
        p, g, D = spec
        cases += 1
        assert D >= 3
        for H in range(D + 1, 3 * D + 8):
            check_windows(D, H, False)
        check_windows(D, k - 1, True)
        for s in range(1, 2 * g):
            n = p * (k - 1) + s
            c = min(s, g)
            holes = {j * p + c for j in range(1, k - 1)}
            holes.update(r for r in range(1, s + 1) if r != c)
            assert len(holes) == k + s - 3
            assert first_unhit(k, n, holes) is None
            if k <= 25:
                assert literal_unhit(k, n, holes) is None
            if s >= 2:
                assert p + s >= (D + 4) * g
                budget = 2 * g - 1 - s
                assert not any(a % p in (1, p - 1) for a in range(0, budget + 1, 2))
            tested += 1
        n0 = D * p + 2 * g
        if (D - 2) * g >= D:
            m = next(n for n in range(p + 1, k + 1) if least_factor(n) == D)
            holes = {k + j * m for j in range(D - 1)}
            assert first_unhit(k, n0, holes) is None
            assert (D - 1) * k <= n0
        else:
            assert (D, g) == (3, 2)
            n = 3 * k - 2
            # Enumerate all two-hole sets that hit all step-one progressions.
            sets = [(a, b) for a, b in combinations(range(1, n + 1), 2)
                    if a <= k and b - a <= k and n - b < k]
            assert sets == [(k - 1, 2 * k - 1), (k, 2 * k - 1), (k, 2 * k)]
            assert all(1 not in (a % 3, b % 3) for a, b in sets)
    print(f"{cases} parameter triples; {tested} upper-boundary lengths; checks passed")


if __name__ == "__main__":
    check()
