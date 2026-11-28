"""Check all digit-line embeddings, the lower witnesses and the small supersaturation bounds."""
from itertools import combinations


def certify(p):
    period = p * p
    cyclic = [[(a + i * d) % period for i in range(p)]
              for a in range(period) for d in range(1, period)]
    words = [sum(1 << x for x in word) for word in cyclic]
    assert all(len(set(word)) == p for word in cyclic)
    witness = sum(1 << (x + p * y) for x in range(1, p) for y in range(1, p))
    assert witness.bit_count() == (p - 1) ** 2
    assert all(word & witness != word for word in words)
    for c in range(p):
        assert [c + p * x for x in range(p)] == cyclic[c * (period - 1) + p - 1]
        for m in range(p):
            w = [x + p * ((c + m * x) % p) for x in range(p)]
            assert w == cyclic[p * c * (period - 1) + p * m]
    if p <= 3:
        for mask in range(1 << period):
            surplus = mask.bit_count() - (p - 1) ** 2
            actual = sum(mask & w == w for w in words)
            assert actual >= p * (p - 1) * surplus
        print(p, "all subsets:", 1 << period)
    else:
        for missing in range(4):
            for holes in combinations(range(period), missing):
                mask = (1 << period) - 1 - sum(1 << x for x in holes)
                actual = sum(mask & w == w for w in words)
                assert actual >= p * (p - 1) * (mask.bit_count() - (p - 1) ** 2)
    print(p, "digit embedding and witness verified")


if __name__ == "__main__":
    for prime in (2, 3, 5, 7):
        certify(prime)
