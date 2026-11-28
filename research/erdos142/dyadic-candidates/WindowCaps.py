"""Integer-convex upper bounds for overlapping finite arithmetic windows."""
from fractions import Fraction

def caps(v):
    """Only the five-term input r(115)<=67 and interval monotonicity."""
    blocks, rem = divmod(v, 115)
    return 67 * blocks + min(rem, 67)

def penalty(a, cap):
    gap = max(0, a - cap)
    return gap * (gap + 1)

def sum_penalties(a, d, rank):
    return sum(penalty(a, rank(v)) for v in range(1,d+1))

def coefficients(n,k,m,d,r,rank,a,psum=None):
    assert n >= (m-1)*d and d>=m>=2
    aa=m*(m-1)//2
    bb=m*(m-1)*(m+1)//6
    c=1-Fraction(m-1,d)
    h=max(Fraction(1,k-1),Fraction(d+1-rank(d+1),d))
    budget=m*(r-c)-(r-1)*h
    if psum is None: psum=sum_penalties(a,d,rank)
    cost=(aa*n+bb*d)*a*(a+1)-2*bb*psum
    cost-=(aa*n-bb*d)*penalty(a,rank(d+1))
    gain=(2*a+1)*(d+1)*aa-d*(d+1)*budget/2
    assert gain>0
    return cost,gain

def bound(*args):
    cost,gain=coefficients(*args)
    return Fraction(cost,gain)

def validate():
    for a in range(12):
        for cap in range(12):
            for x in range(cap+1):
                assert x*x >= (2*a+1)*x-a*(a+1)+penalty(a,cap)
    # Check the multiplicities of every boundary cap directly on small domains.
    for d in range(2,10):
        for ell in range(1,5):
            n=ell*d+4
            counts=[sum(1<=z+ell*u<=n for u in range(d+1)) for z in range(1-ell*d,n+1)]
            assert sorted(counts)==[v for v in range(1,d+1) for _ in range(2*ell)]+[d+1]*(n-ell*d)

def validate_extremal():
    def free(mask, k):
        for shift in range(1,13):
            common=mask
            for i in range(1,k):
                common &= mask >> (i*shift)
            if common:
                return False
        return True

    checks=0
    for k in (3,4,5):
        ranks=[max(x.bit_count() for x in range(1<<length) if free(x,k))
               for length in range(8)]
        for n,m,d in ((9,3,3),(12,3,5),(12,4,4)):
            for a in range((d+1)//2,d+1):
                upper=bound(n,k,m,d,ranks[m],ranks.__getitem__,a)
                for mask in range(1<<n):
                    if free(mask,k):
                        assert mask.bit_count()<=upper
                        checks+=1
    return checks

if __name__=='__main__':
    validate()
    print(validate_extremal(), 'small-set checks')
    result=bound(1<<30,5,115,7704,67,caps,4445)
    assert result==Fraction(201607363197043392,325434611)
    print(result, int(result))
