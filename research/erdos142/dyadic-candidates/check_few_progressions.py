"""Exhaust the affine-window inequality and check both density-envelope witnesses."""
from math import isqrt

def prime_above(n):
    p=n+1
    while any(p%d==0 for d in range(2,isqrt(p)+1)):
        p+=1
    return p

def patterns(n,k):
    return [sum(1<<(a+i*d) for i in range(k))
            for d in range(1,(n-1)//(k-1)+1)
            for a in range(n-(k-1)*d)]

def check(cap=13):
    inequalities=instances=0
    for k in range(3,8):
        witnesses={}
        for n in range(1,cap+1):
            p=prime_above(2*n)
            edges=patterns(n,k)
            values=[(a.bit_count(),sum(a&e==e for e in edges)) for a in range(1<<n)]
            witnesses[n]=max((size,a) for a,(size,count) in enumerate(values) if count==0)
            for length in range(1,n+1):
                rank,mask=witnesses[length]
                index_edges=len(patterns(length,k))
                best=max(size for size,count in values if length*count<=n*size)
                assert best*2*length>=rank*n
                assert best*length*(2*(k-1)-1)<=rank*n*8*(k-1)
                translates=[sum(1<<i for i in range(n) if mask&(1<<((i-shift)%(2*length))))
                            for shift in range(2*length)]
                largest=max(translates,key=int.bit_count)
                size,count=values[largest]
                assert 2*length*size>=n*rank and length*count<=n*size
                for size,count in values:
                    assert size*length*(p-1)<=rank*p*(p-1)+2*index_edges*count
                inequalities+=len(values)
                instances+=1
    print(f'{inequalities:,} affine subset inequalities and {instances} envelope instances passed')

if __name__=='__main__':
    check()
