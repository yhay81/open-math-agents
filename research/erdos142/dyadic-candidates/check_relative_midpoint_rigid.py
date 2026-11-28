"""Direct integer progression and modular rank tests for relative-midpoint-rigid.md."""
from collections import Counter
from itertools import combinations

DIGITS = {0, 1, 2, 4}
PRIME = 101


def in_backbone(x):
    while x:
        x, digit = divmod(x, 7)
        if digit not in DIGITS:
            return False
    return True


def ap_free(points, k):
    return all(
        any(a + j * (b - a) not in points for j in range(2, k))
        for a, b in combinations(sorted(points), 2)
    )


def midpoint_rank(points):
    ordered = sorted(points)
    ids = {x: i for i, x in enumerate(ordered)}
    basis = {}
    for a, b in combinations(ordered, 2):
        c = 2 * b - a
        if c not in ids:
            continue
        row = {ids[a]: 1, ids[c]: 1}
        if PRIME > 2:
            row[ids[b]] = PRIME - 2
        while row:
            i = max(row)
            if i not in basis:
                inverse = pow(row[i], -1, PRIME)
                basis[i] = {j: v * inverse % PRIME for j, v in row.items()}
                break
            factor = row[i]
            for j, v in basis[i].items():
                residue = (row.get(j, 0) - factor * v) % PRIME
                if residue:
                    row[j] = residue
                else:
                    del row[j]
    return len(basis)


def check_case(A, M):
    C = {i for i in range(2 * M + 1) if in_backbone(i)}
    S = {7 * i + j for i in C for j in (0, 2, 4)} | {7 * a + 1 for a in A}
    assert ap_free(S, 4)
    assert max(S) + 1 <= 14 * M + 5
    assert midpoint_rank(S) == len(S) - 2
    reached = {7, 8}
    while len(reached) < len(S):
        added = {2 * v - u for v in reached for u in reached} & (S - reached)
        assert added
        reached.update(added)
    return len(S)


def check_signed_digits():
    table = ((0, 0), (1, 1), (1, 0), (2, 1), (2, 0), (0, 2), (4, 2), (4, 1))
    for digit in range(7):
        for carry in (0, 1):
            j = digit + carry
            s, t = table[j]
            out = int(j == 5)
            assert j == 2 * s - t + 7 * out
            assert 4 * s - 3 * t >= carry - 7 * out
    for x in range(10000):
        rest, place, carry, s, t = x, 1, 0, 0, 0
        while rest or carry:
            rest, digit = divmod(rest, 7)
            j = digit + carry
            u, v = table[j]
            s, t = s + place * u, t + place * v
            place *= 7
            carry = int(j == 5)
        assert 2 * s - t == x and max(s, t) <= 2 * x
        assert in_backbone(s) and in_backbone(t)


def check_square_root_sets():
    E = {0}
    for n in range(1, 7):
        E |= {x + 4 ** (n - 1) for x in E}
        K = E | {2 * x for x in E}
        assert ap_free(K, 4)
        assert min(K) == 0 and max(K) == 2 * (4**n - 1) // 3
        assert set(range(4**n)) <= {u + v for u in K for v in K}
        assert midpoint_rank(K) == len(K) - 2


def main():
    check_signed_digits()
    check_square_root_sets()
    print("Signed-digit telescoping inequalities, 10000 expansions, and six square-root examples verified.")
    assert not any(all((a + j * d) % 7 in DIGITS for j in range(4))
                   for a in range(7) for d in range(1, 7))
    for M in range(1, 10):
        counts = Counter()
        for mask in range(1 << (M - 1)):
            A = {1} | {i + 2 for i in range(M - 1) if (mask >> i) & 1}
            if ap_free(A, 4):
                counts[len(A)] += 1
                check_case(A, M)
        print(f"M={M}, A sets checked={sum(counts.values())}, largest={max(counts)}")
    for M in (24, 48, 120):
        A = {1}
        for x in range(2, M + 1):
            if ap_free(A | {x}, 4):
                A.add(x)
        size = check_case(A, M)
        print(f"M={M}, greedy |A|={len(A)}, |S|={size}, rank mod {PRIME}={size-2}")


if __name__ == "__main__":
    main()
