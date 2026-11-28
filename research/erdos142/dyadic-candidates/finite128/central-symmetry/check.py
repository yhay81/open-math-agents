from pathlib import Path

def sites(mask):
    return {j + 1 for j in range(128) if (mask >> j) & 1}

progressions = [{a + j*d for j in range(5)}
                for d in range(1, 32) for a in range(1, 129 - 4*d)]
assert len(progressions) == 1984

def check72(S):
    assert len(S) == 72 and S == {129 - x for x in S}
    assert not any(P <= S for P in progressions)
    assert all(any(P <= (S | {x}) for P in progressions)
               for x in set(range(1, 129)) - S)

# This published-file benchmark uses bit x for site x.
M = 504581926881004234073541993089199859578
check72(sites(M >> 1))
E = [sites(int(x)) for x in Path("exceptional72.txt").read_text().split()]
assert len(E) == len({frozenset(S) for S in E}) == 15
for S in E:
    check72(S)
    assert min(sum(x % 5 == r for x in S) for r in range(5)) == 2
print("Verified the benchmark and all 15 exceptional symmetric optima against 1,984 progressions and all 56 single additions.")
