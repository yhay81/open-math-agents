"""Check the square-scale dyadic examples, all prime certificates and small crossing tests."""
from functools import cache
from math import gcd, isqrt
CERTIFICATES = {
    3: (2, {2: 1}),
    5: (2, {2: 2}),
    7: (3, {2: 1, 3: 1}),
    11: (2, {2: 1, 5: 1}),
    13: (2, {2: 2, 3: 1}),
    17: (3, {2: 4}),
    19: (2, {2: 1, 3: 2}),
    23: (5, {2: 1, 11: 1}),
    31: (3, {2: 1, 3: 1, 5: 1}),
    47: (5, {2: 1, 23: 1}),
    71: (7, {2: 1, 5: 1, 7: 1}),
    73: (5, {2: 3, 3: 2}),
    89: (3, {2: 3, 11: 1}),
    137: (3, {2: 3, 17: 1}),
    181: (2, {2: 2, 3: 2, 5: 1}),
    199: (3, {2: 1, 3: 2, 11: 1}),
    307: (5, {2: 1, 3: 2, 17: 1}),
    547: (2, {2: 1, 3: 1, 7: 1, 13: 1}),
    683: (5, {2: 1, 11: 1, 31: 1}),
    797: (2, {2: 2, 199: 1}),
    1229: (2, {2: 2, 307: 1}),
    1427: (2, {2: 1, 23: 1, 31: 1}),
    2131: (2, {2: 1, 3: 1, 5: 1, 71: 1}),
    2459: (2, {2: 1, 1229: 1}),
    4513: (7, {2: 5, 3: 1, 47: 1}),
    15331: (2, {2: 1, 3: 1, 5: 1, 7: 1, 73: 1}),
    153443: (5, {2: 1, 17: 1, 4513: 1}),
    16777213: (5, {2: 2, 3: 1, 23: 1, 89: 1, 683: 1}),
    22605091: (11, {2: 1, 3: 1, 5: 1, 23: 1, 181: 2}),
    35905663: (3, {2: 1, 3: 2, 13: 1, 153443: 1}),
    4294967291: (2, {2: 1, 5: 1, 19: 1, 22605091: 1}),
    5594472617641: (13, {2: 3, 3: 1, 5: 1, 1427: 1, 2131: 1, 15331: 1}),
    281474976710597: (2, {2: 2, 797: 1, 2459: 1, 35905663: 1}),
    18446744073709551557: (2, {2: 2, 11: 1, 137: 1, 547: 1, 5594472617641: 1}),
}


@cache
def certified(n):
    if n == 2:
        return True
    generator, factors = CERTIFICATES[n]
    order = 1
    for q, exponent in factors.items():
        assert certified(q) and exponent > 0
        order *= q**exponent
        assert gcd(pow(generator, (n-1)//q, n)-1, n) == 1
    assert order == n-1 and pow(generator, order, n) == 1
    return True


def mersenne_prime(a):
    assert a >= 3 and all(a % i for i in range(2, isqrt(a)+1))
    p = 2**a - 1
    residue = 4
    for _ in range(a-2):
        residue = (residue*residue-2) % p
    assert residue == 0
    return p


def bound(n, p, B, h):
    g = n-p
    rows = (n*n+p-1)//p
    R = rows-n
    assert 0 <= g and n+1 < 2*p
    assert 2 <= h < p and 0 <= R <= h-1
    assert B > 0 and h*(h+1)*(B+g+1) < p
    return rows+p-h+g+1+B*R+(p*h*h//2**B)


def example(a, p):
    n = 2**a
    g = n-p
    options=[]
    for B in range(1, 2*a+2):
        half = (p-1)//(B+g+1)
        h = (isqrt(1+4*half)-1)//2
        R = (n*n+p-1)//p-n
        if max(2,R+1) <= h:
            options.append((bound(n,p,B,h),B,h))
    cap,B,h = min(options)
    assert cap < 2*n
    print(a,g,B,h,2*n-cap,sep="\t")


def ap_starts(bits, k, d):
    block = bits
    used = 0
    output = bits
    width = 1
    while k:
        if k & 1:
            output &= block >> (used*d)
            used += width
        k >>= 1
        if k:
            block &= block >> (width*d)
            width *= 2
    return output


def check_crossings():
    tested = 0
    for p in range(13, 130):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        for g in range(5):
            n = p+g
            for h in range(2,8):
                if (n*n+p-1)//p-n >= h:
                    continue
                J = h*(g+1)
                for B in range(1,8):
                    H = h*B
                    if (h+1)*(H+J) >= p:
                        continue
                    selected = set(range(h*p,n*n,p))
                    selected.update((h-1)*p+r for r in range(p) if not J < r <= J+H)
                    selected.update(range((h-1)*p-g-1,(h-1)*p))
                    missing = (1 << (n*n))-1
                    for x in selected:
                        missing &= ~(1 << x)
                    for d in range(1,n+2):
                        if d != p:
                            starts = ap_starts(missing,n,d)
                            # Every remaining progression lies wholly in [0,hp).
                            assert starts.bit_length() <= max(0,h*p-(n-1)*d)
                        tested += 1
    print("finite crossing tests", tested)


if __name__ == "__main__":
    for a,g in [(24,3),(32,5),(48,59),(64,59)]:
        p = 2**a-g
        assert certified(p)
        example(a,p)
    for a in [31,61,127,521]:
        example(a,mersenne_prime(a))
    check_crossings()
