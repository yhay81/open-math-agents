from math import factorial, gcd, lcm, prod
from count import patterns


def coefficients(m):
    L=lcm(*range(1,m+1))
    G=list(patterns(m))
    output=[]
    for r in range(L):
        hist=[0]*(m+1)
        for phi in G:
            offsets=[(v-i*r)%L for i,v in enumerate(phi)]
            h=(offsets[0]>=r)+sum(a<b for a,b in zip(offsets,offsets[1:]))
            hist[h]+=1
        result=[0]*(m+1)
        for h,weight in enumerate(hist):
            row=[1]
            for i in range(1,m+1):
                delta=(i-h)*L-r
                row=[delta*row[0]]+[a+delta*b for a,b in zip(row,row[1:])]+[row[-1]]
            result=[a+weight*b for a,b in zip(result,row)]
        output.append(result)
    return output


def minimal(a):
    n=len(a)
    return next(d for d in range(1,n+1) if n%d==0 and all(x==a[i%d] for i,x in enumerate(a)))


def run(m):
    L=lcm(*range(1,m+1)); C=coefficients(m); powers=[minimal([row[j] for row in C]) for j in range(m+1)]
    primes=[p for p in range(2,m+1) if all(p%d for d in range(2,p))];rad=prod(primes)
    for r in range(L):
        K=sum(C[r]); n=r+L*4
        from count import formula
        if r in (0,1,L-1):
            direct=formula(n,m,list(patterns(m)))
            assert sum(C[r][j]*n**j for j in range(m+1)) == direct*factorial(m)*L**m
    if m>=2:
        assert powers[-2]==rad
        assert lcm(*powers[-3:])==gcd(L,rad*(m-1))
        for j in range(2,m+1):
            bound=gcd(L,rad*lcm(*range(m-j+1,m+j-2)))
            assert bound%lcm(*powers[-j-1:])==0
        units=[u for u in range(L) if gcd(u,L)==1]
        G=C[0][-1];scale=G*m*(m-1)
        for r in range(L):
            # C stores coefficients times M! L^M. L*P_r is the average (L-(u-r)%L) over nonzero differences.
            gen=sum(L-(u-r)%L for u in units if (u-r)%L)
            assert 2*len(units)*C[r][-2]==scale*(L*len(units)-2*gen)
    print('M',m,'L',L,'coefficient periods in descending degree',list(reversed(powers)), 'minimum',lcm(*powers),flush=True)


if __name__=='__main__':
    for m in range(1,7):run(m)
