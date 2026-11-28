"""Exact three-row certificates for all six-element subsets of the ninth roots."""
from collections import Counter
from itertools import combinations
from math import gcd

m=9
representatives=[
    ((0,1,2,3,4,5), ((0,1),(1,4),(2,1))),
    ((0,1,2,3,4,6), ((0,3),(3,3),(6,3))),
    ((0,1,3,4,6,7), ((0,3),(3,3),(6,3))),
]
covered=set()
for domain,rows in representatives:
    orbit=set()
    for u in range(m):
        if gcd(u,m)!=1:continue
        for b in range(m):
            image=lambda x:(u*x+b)%m
            sites=tuple(sorted(image(x) for x in domain))
            endpoints=Counter(); interiors=Counter()
            for a,h in rows:
                x=tuple(image(a+i*h) for i in range(4))
                assert all(z in sites for z in x) and len(set(x))>=3
                assert len({(y-z)%m for z,y in zip(x,x[1:])})==1
                endpoints.update((x[0],x[3])); interiors.update((x[1],x[2]))
            assert endpoints==interiors
            orbit.add(sites)
    assert not covered & orbit
    covered.update(orbit)
    print(domain,len(orbit))
assert covered==set(combinations(range(9),6))
print("all 84 six-point subsets admit three balanced genuine four-term progressions")
