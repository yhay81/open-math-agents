"""Test the prime-gap formula, its induction windows and its finite witnesses."""
from functools import cache
from math import isqrt


def prime_tables(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for i in range(p * p, limit + 1, p):
                if least[i] == i:
                    least[i] = p
    prime = [0] * (limit + 1)
    cutoff = [3] * (limit + 1)
    for k in range(2, limit + 1):
        prime[k] = k if least[k] == k else prime[k - 1]
        if k != prime[k]:
            cutoff[k] = max(cutoff[k - 1], least[k])
    return prime, cutoff


def parameters(n, k, p, cutoff):
    gap = k - p
    if gap < 2 or p < 2 * cutoff * gap or n > p * (k - 1):
        return None
    holes = (n - 2 * gap) // p
    return holes if holes >= cutoff + 1 else None


def hits(n, k, holes):
    return all(any(a <= x <= a + (k - 1) * d and (x - a) % d == 0 for x in holes)
               for d in range(1, (n - 1) // (k - 1) + 1)
               for a in range(1, n - (k - 1) * d + 1))


def check_local_arithmetic(k, p, h, cutoff):
    gap = k - p
    n = h * p + 2 * gap
    upper = [0] + [i * k if i <= cutoff else i * p + 2 * gap for i in range(1, h)] + [n + 1]
    lower = [n + 1 - upper[h - i] for i in range(h + 1)]
    for d in range(2, cutoff + 1):
        for j in range(1, h - 1):
            starts = range(max(1, j - d + 2), min(j, h - d) + 1)
            assert max(lower[a + d] - upper[a - 1] - 1 for a in starts) >= d * k
    assert 2 * k - 1 + (h - 2) * p == n - 1


def check_construction(n, k, p, t):
    max_step = (n - 1) // (k - 1)
    last = k + (t - 1) * p
    assert 1 <= k <= last <= n and max_step <= t and max_step < p
    assert n - last < k and p <= k
    if n <= 480:
        assert hits(n, k, [k + i * p for i in range(t)])


def direct_search(n, k, budget):
    # Independent branch-and-bound on arithmetic progressions for small controls.
    edges = [sum(1 << (a + i*d) for i in range(k))
             for d in range(1, (n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
    @cache
    def search(chosen, left):
        remaining = [e for e in edges if not e & chosen]
        if not remaining:
            return True
        occupied = 0
        packed = 0
        for e in remaining:
            if not occupied & e:
                occupied |= e
                packed += 1
        if packed > left:
            return False
        edge = remaining[0]
        return any(search(chosen | (1 << x), left - 1)
                   for x in range(n) if edge & (1 << x))
    return search(0, budget)


def main():
    prime, cutoff = prime_tables(2 * isqrt(1 << 32))
    count = saved = 0
    examples = []
    for j in range(7, 33):
        n = 1 << j
        for k in range(isqrt(n) + 1, 2 * isqrt(n) + 1):
            p = prime[k]
            t = parameters(n, k, p, cutoff[k])
            if t is None:
                continue
            count += 1
            check_construction(n, k, p, t)
            if t < n // p:
                saved += 1
                if len(examples) < 15 and t > n // k:
                    examples.append((j, n, k, p, t, n - t))
    print('eligible dyadic pairs', count)
    print('pairs saving one point over deleting a full residue class', saved)
    for row in examples:
        print(*row)
    for k in range(9, 170):
        p = prime[k]
        if k - p >= 2 and p >= 2 * cutoff[k] * (k - p):
            for h in range(cutoff[k] + 1, min(80, k)):
                check_local_arithmetic(k, p, h, cutoff[k])
    print('All sliding-window and sentinel inequalities passed.')
    # These controls test both sides via a separate search at a threshold.
    k = 15
    p = prime[k]
    for n in (55, 56, 57):
        t = (n - 2 * (k - p)) // p
        assert direct_search(n, k, t) and not direct_search(n, k, t - 1)
        print('independent exhaustive control', n, k, n - t)


if __name__ == '__main__':
    main()
