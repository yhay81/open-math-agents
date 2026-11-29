"""Certify the exact local fractional chromatic numbers."""
import json
from pathlib import Path
from fractions import Fraction as Q
from verify import progressions,reflected
from verify70 import HALVES,max_weight
families=json.loads(Path(__file__).with_name('fractional.json').read_text())
for n,(w,cap) in HALVES.items():
    maximum,total=max_weight(n,w)
    data=families[str(n)]
    coverage=[Q() for _ in range(n)];cost=Q()
    for m,raw in data:
        mask=int(m,16);val=Q(raw)
        assert 0 < val and 0<=mask<1<<n
        for version in (mask,reflected(mask,n)):
            assert all(version&e!=e for e in progressions(n,5))
            for i in range(n):
                if version>>i&1: coverage[i]+=val/2
        cost+=val
    assert all(v==1 for v in coverage) and cost==Q(total,maximum)
    print(f'chi_f([{n}],5) = {cost}, certified by {len(data)} independent reflection pairs')
