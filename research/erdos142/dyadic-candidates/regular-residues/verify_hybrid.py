"""Check a fixed-size balanced family directly on the 128 original sites."""
from fractions import Fraction
from pathlib import Path
import json,sys
from verify import progressions,reflected
for name in sys.argv[1:]:
    data=json.loads(Path(name).read_text())
    n,k,L=(data[x] for x in ['n','k','L']);edges=progressions(n,k)
    assert n==128 and k==5
    coverage=[Fraction() for _ in range(n)]; total=Fraction()
    for mask,prob in data['balanced']:
        m=int(mask,16); p=Fraction(prob)
        assert p>0 and m>=0 and m<1<<n and m.bit_count()==L
        total+=p
        for s in (m,reflected(m,n)):
            assert all(e&s!=e for e in edges)
            for i in range(n):
                if s>>i&1:coverage[i]+=p/2
    assert total==1 and all(p==Fraction(L,n) for p in coverage)
    print(f'{L} selected sites; all {n} marginals exactly {L}/{n}; all {len(edges)} APs checked for '
          f'{2*len(data["balanced"])} masks; total probability 1')
