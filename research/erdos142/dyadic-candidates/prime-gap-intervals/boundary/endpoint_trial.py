"""Enumerate front-end repairs of an otherwise regular prime lattice."""
from functools import lru_cache
from itertools import combinations
import sys


def residual(k, n, fixed, cutoff):
    fixed = sorted(fixed)
    mask = (1 << cutoff) - 1
    constraints = set()
    for d in range(1, (n - 1) // (k - 1) + 1):
        prev = [r - d if r else 0 for r in range(d)]
        end = [n - (n - r) % d + d for r in range(d)]
        for x in fixed + end:
            r = x % d
            start = prev[r] + d
            last = x - d
            for a in range(start, last - (k - 1) * d + 1, d):
                edge = 0
                for j in range(k):
                    v = a + j * d
                    if v > cutoff:
                        break
                    edge |= 1 << (v - 1)
                constraints.add(edge)
            prev[r] = x
    return sorted(constraints, key=int.bit_count)


def repair(k, p, s, m, c):
    t, n = k-2, p*(k-1)+s
    fixed = [j*p+c for j in range(m+1, t+1)]
    cutoff = min(n-1, (m+1)*p+c-1)
    edges = residual(k, n, fixed, cutoff)
    if not edges or not edges[0]:
        return None
    if s>m+2:
        return None
    @lru_cache(maxsize=3000)
    def rec(rest, budget):
        if not rest:
            return 0
        if not budget:
            return None
        occupied = 0
        count = 0
        for e in rest:
            if not occupied & e:
                occupied |= e
                count += 1
                if count>budget:
                    return None
        e = rest[0]
        while e:
            x = e & -e
            e ^= x
            nxt = tuple(f for f in rest if not f & x)
            ans = rec(nxt,budget-1)
            if ans is not None:
                return x|ans
        return None
    x = rec(tuple(edges), m+1)
    if x is None:
        return None
    return [i+1 for i in range(cutoff) if x>>i &1] + fixed


if __name__=='__main__':
    from check import first_unhit
    k, p, s, stop = map(int,sys.argv[1:])
    for m in range(1,stop+1):
        for c in range(1, s+1):
            ans = repair(k,p,s,m,c)
            if ans is not None:
                print(k,p,s,m,c,ans,flush=True)
                assert len(ans)<=k-1 and first_unhit(k,p*(k-1)+s,set(ans)) is None
                raise SystemExit(0)
        print('no endpoint repair',k,s,m,flush=True)
