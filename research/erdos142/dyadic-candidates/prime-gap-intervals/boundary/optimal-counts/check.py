"""Direct AP checks on every column-type assignment in small examples."""
from itertools import product


def formula(k, p, s):
    g = k - p
    h = s - g
    base = s * k ** (s - 1)
    if h <= 0:
        return base
    failed = (k - 2) ** g * (k - 1) ** (h - 1)
    repeated = (k - 2) ** (g + 1) * (k - 1) ** (h - 2) if h > 1 else 0
    return base - h * (h + 1) * failed + h * (h - 1) * repeated


def direct(k, p, s):
    n = p * (k - 1) + s
    edges = [sum(1 << (a + j*d) for j in range(k))
             for d in range(1, (n - 1) // (k - 1) + 1)
             for a in range(n - (k - 1)*d)]
    count = 0
    for r in range(s):
        main = sum(1 << (r + j*p) for j in range(1, k-1))
        residual = [e for e in edges if not e & main]
        columns = [[1 << (u + j*p) for j in range(k)] for u in range(s) if u != r]
        for sites in product(*columns):
            choice = sum(sites)
            count += all(e & choice for e in residual)
    return count


if __name__ == '__main__':
    for k,p in [(6,5),(8,7),(9,7),(10,7),(15,13),(16,13)]:
        for s in range(1, min(p, 2*(k-p), 5) + 1):
            value=direct(k,p,s)
            assert value==formula(k,p,s), (k,p,s,value,formula(k,p,s))
            print(k,p,s,value)
