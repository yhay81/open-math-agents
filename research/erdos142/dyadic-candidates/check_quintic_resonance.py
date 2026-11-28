"""Exact audit of parallel fourth-orbit and progression equations at a fixed root."""
from fractions import Fraction
from itertools import permutations

orbit = set(permutations((2, -1, -2, 1))) | set(permutations((1, 1, -1, -1)))
ap = set(permutations((1, 1, -2)))
exceptional_ratios=set()
minor_bound=0
for root, one, c, d in orbit:
    for b, c1, d1 in ap:
        det=c*d1-d*c1
        minor_bound=max(minor_bound,abs(det))
        if det:
            continue
        # At root=0 and first input a=1, eliminate c,d between
        # one+c*x+d*y=0 and b*t+c1*x+d1*y=0.
        t=Fraction(one*c1,c*b)
        exceptional_ratios.add(t)
        assert t in (Fraction(1,2),-1,2)
assert exceptional_ratios == {Fraction(1,2),-1,2}
assert minor_bound<128
print('Parallel output rows force a forbidden anchored input ratio:', sorted(exceptional_ratios))
print('Maximum absolute nonparallel determinant:',minor_bound)
