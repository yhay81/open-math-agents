"""Verify the sharp affine-window LP obstruction to r_5(128) <= 77.

Run with plain Python. The interval-rank data are the OEIS A003004 b-file.
The two rational vectors attain 78 even with their respective end bits fixed.
"""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
N = 128
TABLE = Path(sys.argv[1]) if len(sys.argv)>1 else HERE / "b003004.txt"


def read_ranks():
    ranks = dict(tuple(map(int, row.split())) for row in TABLE.read_text().splitlines() if row.strip())
    assert list(sorted(ranks)) == list(range(1, 116))
    assert ranks[13] == 11 and ranks[115] == 67
    return ranks


def boundary_patterns():
    """All configurations on [1,13] containing exactly 11 entries and no 5-AP."""
    from itertools import combinations
    aps = [set(range(i, i + 5*d, d)) for d in range(1, 4) for i in range(1, 14-4*d)]
    sites = set(range(1, 14))
    holes = {h for h in combinations(sorted(sites), 2) if all(set(h) & ap for ap in aps)}
    assert holes == {(4, 9), (5, 10)}
    # If both inward-reading hole patterns are (4,9), the short complement
    # of [5,119] has at most ten occupied sites.
    rejected = {4, 9, N+1-4, N+1-9}
    assert len((set(range(1, 5)) | set(range(120, 129))) - rejected) == 10


def verify(test, ranks):
    den, row = [['60', '60 60 60 60 0 60 60 60 60 0 60 60 60 42 0 18 24 47 55 42 21 36 13 1 1 34 1 1 43 46 36 43 40 1 1 28 1 32 38 40 30 40 45 43 39 48 39 53 43 47 48 48 44 40 1 51 56 42 48 42 32 27 40 41 27 46 42 44 45 42 40 1 50 1 22 43 47 48 42 1 46 52 53 1 51 45 47 26 42 1 47 50 35 37 39 45 43 35 47 1 1 46 41 43 30 29 29 0 30 17 31 31 30 0 46 60 60 60 0 60 60 60 60 0 60 60 60 60'], ['60', '60 60 60 60 0 60 60 60 60 0 60 60 60 54 0 32 37 42 28 28 28 0 16 28 32 1 45 41 48 50 1 1 50 46 33 1 36 38 33 39 1 27 52 43 57 58 1 57 39 38 51 39 41 46 1 1 1 36 32 44 24 36 1 36 39 44 41 40 39 47 51 47 43 45 49 51 50 40 45 52 1 49 1 1 43 57 50 37 50 37 47 42 28 38 1 34 43 41 33 22 57 29 56 1 1 12 27 30 51 21 48 33 30 36 0 60 60 60 60 0 60 60 60 60 0 60 60 60']][test]
    den, x = int(den), list(map(int, row.split()))
    assert den > 0 and len(x) == N and all(0 <= y <= den for y in x)
    holes = {5, 10, 119, 124} if test == 0 else {5, 10, 120, 125}
    for i in [*range(1, 14), *range(116, 129)]:
        assert x[i-1] == (0 if i in holes else den)
    assert x[14] == 0 and x[113 if test == 0 else 114] == 0
    assert sum(x) == 78*den
    count = 0
    for k, maximum in ranks.items():
        for d in range(1, 1 + ((N-1)//(k-1) if k > 1 else 1)):
            for i in range(N - (k-1)*d):
                assert sum(x[i+j*d] for j in range(k)) <= den*maximum
                count += 1
    return count


if __name__ == "__main__":
    tab = read_ranks()
    boundary_patterns()
    for case in (0, 1):
        nchecked = verify(case, tab)
        print(f"Case {case+1}: total exactly 78, all {nchecked} affine windows pass.")
