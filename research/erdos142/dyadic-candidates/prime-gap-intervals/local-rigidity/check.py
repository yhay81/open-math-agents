from itertools import product
from math import lcm


def progressions(n, blocks):
    width = n * blocks
    return [sum(1 << (start + i * step) for i in range(n))
            for step in range(1, (width - 1) // (n - 1) + 1)
            for start in range(width - (n - 1) * step)]


def check_large_run(n, blocks, sites):
    assert [v // n for v in sites] == list(range(blocks))
    for step in range(1, (blocks * n - 1) // (n - 1) + 1):
        for start in range(blocks * n - (n - 1) * step):
            assert any((v - start) % step == 0 and 0 <= v - start <= (n - 1) * step
                       for v in sites)


def check_examples():
    count = 0
    for m in range(3, 7):
        modulus = lcm(*range(1, m + 1))
        n = 2 * m * modulus + 3
        e = n - (n - 1) % modulus
        for gaps in product((e, e - modulus), repeat=m - 1):
            points = [n - 1]
            for gap in gaps:
                points.append(points[-1] + gap)
            check_large_run(n, m, points)
            count += 1
        n = modulus + 1
        for kink in range(1, m):
            points = [n * (i + 1) - 1 - (modulus if i >= kink else 0) for i in range(m)]
            check_large_run(n, m, points)
            count += 1
    return count


def check_propagation():
    tested = 0
    for n, m in [(5, 3), (6, 4), (7, 5), (8, 5)]:
        rows = progressions(n, m)
        for offsets in product(range(n), repeat=m):
            x = [n * i + a for i, a in enumerate(offsets)]
            mask = sum(1 << v for v in x)
            if not all(mask & r for r in rows):
                continue
            for z in (x, [n * m - 1 - v for v in reversed(x)]):
                for i in range(m-2):
                    e = z[i+1]-z[i]
                    for j in range(i+2,m):
                        t = j-i
                        new_gap = z[j]-z[j-1]
                        assert (new_gap-e) % lcm(*range(1,t+2)) == 0
                        if new_gap != e:
                            break
            tested += 1
    return tested


if __name__ == '__main__':
    print('constructed examples', check_examples())
    print('exhaustive short runs', check_propagation())
