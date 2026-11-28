"""Check cyclic alphabets, digit carries, matching, rotations, and period lifting."""
from itertools import product
from math import gcd
from random import Random

DIGITS = {37: (0, 1, 3, 7, 17, 24, 25, 28, 29, 35), 7: (0, 1, 2, 4)}


def labels(base, digits, depth):
    result = {0}
    for _ in range(depth):
        result = {base * high + low for high in result for low in digits}
    return result


def pairs(points, mod, shift):
    return {x for x in points if (x + shift) % mod in points}


def no_progressions(points, mod, length):
    return all(any((x + i * d) % mod not in points for i in range(1, length))
               for d in range(1, mod) for x in points)


def match(starts, shift, mod):
    used = set()
    for x in sorted(starts):
        y = (x + shift) % mod
        if x not in used and y not in used:
            used.update((x, y))
    return len(used) // 2


def integer_lift(points, mod):
    extended = points | {x + mod for x in points}
    for d in range(mod):
        assert sum(x + d in extended for x in points) == len(pairs(points, mod, d))


def small_crt_test():
    h, p = 37, 11
    assert gcd(h, p) == 1
    rng = Random(142)
    fibers = {}
    s = (0, 1, 3)  # a cyclic three-free set modulo 11
    assert no_progressions(set(s), p, 3)
    for u in DIGITS[h]:
        a, b = rng.randrange(1, p), rng.randrange(p)
        fibers[u] = {(a * v + b) % p for v in s}
    universe = {x for x in range(h * p) if x % p in fibers.get(x % h, ())}
    assert no_progressions(universe, h * p, 3)
    integer_lift(universe, h * p)
    for d in range(h * p):
        count = sum(len({v for v in fiber if (v + d) % p in fibers.get((u + d) % h, ())})
                    for u, fiber in fibers.items())
        assert count == len(pairs(universe, h * p, d))
    for v in range(1, p):
        total = sum(len(pairs({a*x % p for x in s}, p, v)) for a in range(1, p))
        assert total == len(s) * (len(s) - 1)


if __name__ == '__main__':
    for b, k, depths in ((37, 3, (1, 2)), (7, 4, (1, 2, 3))):
        for t in depths:
            alphabet = labels(b, DIGITS[b], t)
            modulus = b**t
            assert no_progressions(alphabet, modulus, k)
            reps = [len(pairs(alphabet, modulus, e)) for e in range(modulus)]
            assert min(reps) >= 2**t
            for e in range(1, modulus):
                assert 3 * match(pairs(alphabet, modulus, e), e, modulus) >= reps[e]
            integer_lift(alphabet, modulus)
            print(f'modulus {modulus}: {len(alphabet)} labels, minimum {min(reps)} pairs')
    small_crt_test()
    print('CRT fibers, affine self-intersection averages, and ordinary lifts agree')
