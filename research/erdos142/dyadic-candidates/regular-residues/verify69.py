"""Check the balanced 69-point lower bound in [128] with exact rational arithmetic."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
from verify import progressions,reflected

here=Path(__file__).parent
sizes={25:2,26:3}
data=json.loads((here/'factor69.json').read_text())
L=data['L']
assert L==69
state_total=0
state_slots=defaultdict(Fraction)
mask_slots=defaultdict(Fraction)
incidence={n:[Fraction() for _ in range(n)] for n in sizes}
edges={n:progressions(n,5) for n in sizes}
for key,numer,denom in data['mix']:
    wt=Fraction(numer,denom)
    assert wt>0
    if key[0]=='state':
        _,omitted,short,long=key
        groups={25:short,26:long}
        assert omitted in sizes and sum(short)+sum(long)==L
        for n,slots in groups.items():
            assert len(slots)==sizes[n]-(n==omitted)
            for m in slots:
                state_slots[n,m]+=wt
        state_total+=wt
    else:
        tag,n,m,mask=key
        assert tag=='mask' and n in sizes and mask.bit_count()==m
        assert mask>=0 and mask<1<<n
        mask_slots[n,m]+=wt
        for version in (mask,reflected(mask,n)):
            assert all(e&version !=e for e in edges[n])
            for i in range(n):
                if version>>i&1: incidence[n][i]+=wt/2
assert state_total==1 and mask_slots==state_slots
for n in sizes:
    assert all(w==Fraction(L*sizes[n],128) for w in incidence[n])
print('69 points, one omitted residue; each of 128 sites has marginal exactly 69/128.')
