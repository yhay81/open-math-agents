"""Exact safe slopes in the rational cluster computation and several prime fields."""
from fractions import Fraction as Q
from itertools import product

STEPS = {Q(a,v) for a in (-2,-1,1,2) for v in (1,2,3)}
BAD = {Q(s)*b for s in (-1,1) for b in (Q(1,2),1,Q(3,2),2,3,4)}

def main():
    candidates={Q(offset)+gap*s for offset,gap,s in product(range(-2,3),range(-3,4),STEPS)}
    tested=set()
    for t in candidates:
        domain={0,1,2,t,t+1,t+2}
        if any(all(x+j*s in domain for j in range(4)) for x,s in product(domain,STEPS)):
            tested.add(t)
    assert tested==BAD
    for p in (67,71,101,127,251):
        image={b.numerator*pow(b.denominator,-1,p)%p for b in BAD}
        caught=set()
        for t in range(p):
            domain={0,1,2,t,(t+1)%p,(t+2)%p}
            for x,y in product(domain,repeat=2):
                if x!=y and (2*y-x)%p in domain and (3*y-2*x)%p in domain:
                    caught.add(t)
                    break
        assert caught==image
        assert not set.intersection(*({s*t%p for t in image} for s in (1,2,3,4)))
    print('The rational bad list and all safe-step claims passed for five sample prime fields.')

if __name__=='__main__':
    main()
