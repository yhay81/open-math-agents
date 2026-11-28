"""Check exact hole-count formulas, including a small independent exhaustive test."""
from itertools import combinations_with_replacement
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def largest_rough(k, limit):
    return next(n for n in range(k, 0, -1)
                if all(gcd(n, d) == 1 for d in range(2, limit + 1)))


def progressions(k, n):
    return [sum(1 << (x + i * step) for i in range(k))
            for step in range(1, (n - 1) // (k - 1) + 1)
            for x in range(n - (k - 1) * step)]


def small_tests():
    instances = configurations = 0
    for k in range(3, 15):
        for q in range(2, min(k, 7)):
            aps = progressions(k, q * k)
            count = 0
            for rev in combinations_with_replacement(range(k), q):
                # The length-k intervals imply one per block, with weakly decreasing offsets.
                holes = sum(1 << (i * k + t) for i, t in enumerate(reversed(rev)))
                count += all(holes & ap for ap in aps)
                configurations += 1
            m = largest_rough(k, q)
            predicts = (q - 1) * (k - m) <= k - 1
            assert bool(count) == predicts, (k, q, count, m)
            if predicts:
                holes = sum(1 << (k - 1 + i * m) for i in range(q))
                assert all(holes & ap for ap in aps)
            if k == 2 * q and q % 2 == 0 and q >= 4 and prime(k - 1):
                assert count == q + 1, (k, q, count)
            instances += 1
    print(f'{instances} small (k,q) instances, {configurations} ordered hole patterns')


def dyadic_tests():
    entries = attained = omitted = 0
    examples = {(4, 1), (5, 1), (6, 1), (8, 1), (13, 1), (32, 1)}
    for a in range(3, 33):
        k = 2 ** a
        p = next(n for n in range(k - 1, 1, -2) if prime(n))
        g = k - p
        for t in range(1, a + 1):
            Q, q = 2 ** t, 2 ** (a - t)
            n = q * k
            u = n // p - q
            assert p > q and 0 <= u
            # Deleting multiples of p hits all progressions; disjoint blocks need q hits.
            if u == 0:
                exact = True
            else:
                # Any hitting set with q+u-1 holes has this many consecutive singleton blocks.
                length = (q - u + 1 + u - 1) // u
                assert length >= 1
                if length * length >= k:
                    m = p if length < p else 1
                else:
                    m = largest_rough(k, length)
                exact = (length - 1) * (k - m) > k - 1
            entries += 1
            attained += exact
            omitted += not exact
            if k >= 4 * g * g:
                assert exact and u == g // Q
            if (a, t) in examples:
                print(f'a={a} t={t} N={n} k={k} p={p} holes={q+u} exact={exact} r={n-q-u}')
    print(f'{entries} dyadic instances; {attained} exact by the run test; {omitted} unresolved')


if __name__ == '__main__':
    small_tests()
    dyadic_tests()
