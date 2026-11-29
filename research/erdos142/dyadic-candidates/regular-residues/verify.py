"""Exact replay of the two small certificates and their five-lane extension."""
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

def progressions(n, k):
    return [sum(1 << (a+i*d) for i in range(k))
            for d in range(1, 1+(n-1)//(k-1)) for a in range(n-(k-1)*d)]

def reflected(mask, n):
    return sum(1 << (n-1-i) for i in range(n) if mask >> i & 1)

def run():
    rows=json.loads(Path(__file__).with_name('witnesses.json').read_text())
    for n in (25,26):
        edges=progressions(n,5)
        weights=[0]*n
        total=0
        for mask,w in rows[str(n)]:
            assert 0 <= mask < 1 << n and mask.bit_count() == 17 and w > 0
            for a in (mask,reflected(mask,n)):
                assert all((a & e) != e for e in edges)
                for i in range(n):
                    weights[i]+=w*((a >> i)&1)
                total+=w
        assert all(w*n==17*total for w in weights)
        valid=0
        for H in combinations(range(n), n-18):
            holes=sum(1<<i for i in H)
            if not all(holes & e for e in edges):
                continue
            valid+=1
            ends=(0 in H)+(n-1 in H)
            if n==25:
                assert ends==0
            else:
                assert 3*ends <= sum(i in H for i in (9,10,15,16))
        print(f'n={n}: 17-point certificate has {len(rows[str(n)])} reflection pairs; '
              f'{valid} plausible 18-point sets verified against separator')
    sizes=(26,26,26,25,25)
    omit=[1-Fraction(4*s,128) for s in sizes]
    assert sum(omit)==1
    assert all((1-w)*Fraction(17,s)==Fraction(68,128) for w,s in zip(omit,sizes))
    print('n=128: exactly 68 points, each inclusion probability 17/32')
if __name__=='__main__':
    run()
