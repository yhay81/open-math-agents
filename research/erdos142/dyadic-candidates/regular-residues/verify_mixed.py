"""Check a weighted cover of the ordinary five-term progression hypergraph."""
from fractions import Fraction
from pathlib import Path
import json
data=json.loads(Path(__file__).with_name('mixed-probe.json').read_text())
n=data['n']
degree=[0]*n
mass=0
sizes=set()
for mask,weight in data['balanced_cover']:
    points={i for i in range(n) if int(mask,16)>>i&1}
    assert 0<int(mask,16)<2**n and weight>0
    for d in range(1,(n-1)//4+1):
        for a in range(n-4*d):
            assert any(a+j*d not in points for j in range(5))
    sizes.add(len(points))
    for i in points:
        degree[i]+=weight
        degree[n-1-i]+=weight
    mass+=2*weight
minimum=Fraction(min(degree),mass)
assert n*minimum==Fraction(data['effective_size'])
print('sample sizes',sorted(sizes),'supports',len(data['balanced_cover']))
print('minimum inclusion probability',minimum,'fractional chromatic upper',1/minimum)
print('effective uniform expected size after thinning',n*minimum,float(n*minimum))
