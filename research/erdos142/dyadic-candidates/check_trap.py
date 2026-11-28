"""Exact finite part of the all-length four-progression check; Python standard library."""
from fractions import Fraction
from itertools import combinations

def four_ap(a):
    return [(x,y-x) for x,y in combinations(sorted(a),2)
            if 2*y-x in a and 3*y-2*x in a]

def support(k):
    return {0,1}|{r+c*2**i for i in range(k+1)
                   for r,c in ((1,3),(1,-5),(0,12),(0,-10))}

# At i>=3 every ray is 0 or 1 mod 8. At i>=6 all magnitudes exceed 86.
E={x for x in support(2) if x%8 not in (0,1)}
assert E=={-20,-19,-10,-9,-4,4,7,12,13}
lo=min(E)-2*(max(E)-min(E))
hi=max(E)+2*(max(E)-min(E))
assert (lo,hi)==(-86,79)
small={x for x in support(5) if lo<=x<=hi}
assert four_ap(small)==[]
for a in range(8):
    for d in range(8):
        row=[(a+j*d)%8 for j in range(4)]
        if sum(x in (0,1) for x in row)>=3:
            assert len(set(row))==1

# Check every transition, including exact expected lifetimes of the chosen policy.
for k in range(1,17):
    H=Fraction(3*2**k-2)
    t=Fraction(0)
    for _ in range(k):
        t=1+(H+t)/2
    assert H==1+t
    S=support(k)
    assert len(S)==4*(k+1)+2
    assert min(S)==-10*2**k and max(S)==12*2**k
    for left,center,right in ((-4,0,4),(-10,1,12)):
        assert {left,center,right}<=S and left+right==2*center
    for i in range(k):
        for r,c in ((1,3),(1,-5),(0,12),(0,-10)):
            x=r+c*2**i
            y=r+c*2**(i+1)
            assert r in S and x in S and y in S and r+y==2*x
    assert not four_ap(S)
print('exceptional points',sorted(E))
print('finite window',lo,hi,'support',sorted(small),'four-progressions',four_ap(small))
print('checked every residue start and step mod 8')
print('checked all transitions and exact hub time 3*2^k-2 for k=1..16')
