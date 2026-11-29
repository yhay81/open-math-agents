from itertools import combinations_with_replacement
from math import comb, lcm
from count import patterns


def formula(n,m,s,tables):
    width=n-s
    if width>m:
        modulus=lcm(*range(1,m+1))
        total=0
        for row in tables:
            offsets=[(x-i*n-s)%modulus for i,x in enumerate(row)]
            ascents=sum(a<b for a,b in zip(offsets,offsets[1:]))
            high=(width-1-offsets[0])//modulus
            total+=comb(high-ascents+m,m)
        return total
    total=0
    for word in combinations_with_replacement(range(width),m):
        points=[(i+1)*n-width+b for i,b in enumerate(reversed(word))]
        if not all(len({x%d for x in points[i:i+d]})==d for d in range(1,m+1)
                   for i in range(m-d+1)):
            continue
        needed=set(range(m+1-width))
        total+=needed.issubset({x%(m+1) for x in points})
    return total


def direct(n,m,s):
    length=n*m+s
    edges=[sum(1<<(a+d*j) for j in range(n)) for d in range(1,(length-1)//(n-1)+1)
           for a in range(length-(n-1)*d)]
    count=0
    # Any other offset word already misses n consecutive sites.
    for word in combinations_with_replacement(range(n),m):
        holes=sum(1<<(i*n+x) for i,x in enumerate(reversed(word)))
        count+=all(row&holes for row in edges)
    return count


if __name__=='__main__':
    total=0
    for m,limit in [(1,7),(2,9),(3,10),(4,10),(5,8),(6,8)]:
        tables=list(patterns(m))
        for n in range(m+1,limit+1):
            prior=n**m
            for s in range(n):
                value=formula(n,m,s,tables)
                assert direct(n,m,s)==value,(n,m,s)
                assert value<=prior
                prior=value
                total+=1
    print('two-region tail counts compared with every actual progression:',total)
