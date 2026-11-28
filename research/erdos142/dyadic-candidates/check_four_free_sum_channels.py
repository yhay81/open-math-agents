"""Verify the finite cyclic digit and the dyadic band geometry exactly."""
from fractions import Fraction
from itertools import product

p = 17
digits = {x*x % p for x in range(1, p)}
assert digits == {1, 2, 4, 8, 9, 13, 15, 16}
assert all(any((a+i*h) % p not in digits for i in range(4))
           for a in range(p) for h in range(1, p))
for sign in (-1, 1):
    counts = [sum((h+sign*x) % p in digits for x in digits) for h in range(p)]
    assert sorted(counts) == [3]*8+[4]*8+[8]
print("nonzero quadratic residues mod 17: 8 digits, minimum 3 ordered pairs per sum and difference")
T={0}
for t in range(1,4):
    T={17*x+b for x in T for b in digits}; modulus=17**t
    counts=[0]*modulus
    for a,b in product(T,repeat=2):counts[(a+b)%modulus]+=1
    assert min(counts)>=3**t
    assert all(any((x+i*h)%modulus not in T for i in (2,3))
               for x in T for y in T if (h:=(y-x)%modulus))
    print(t,modulus,len(T),min(counts))
for n in range(32,65):
    u=14 if n==45 else 13
    v=n-u
    for w in (u,v):
        a=Fraction(w,32)-Fraction(1,64); b=a+Fraction(1,32)
        assert 0<a<b
        assert not any(2*a<=Fraction(2)**j<=2*b for j in range(-3,4))
        assert a-b/32>max(b/32,b-a)
print("all 33 pairs of bands exclude dyadic within-band sums and separate the repeated scales")
