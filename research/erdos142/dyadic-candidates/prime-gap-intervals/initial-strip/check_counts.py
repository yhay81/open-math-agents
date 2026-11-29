"""Directly test the counted principal-column configurations at small parameters."""
from itertools import product

def direct(p,k,s):
    n=p*(k-1)+s
    aps=[sum(1<<(a+j*d) for j in range(k))
         for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
    total=0
    for r in range(s):
        principal=sum(1<<(r+j*p) for j in range(1,k-1))
        remaining=[row for row in aps if not row&principal]
        lanes=[u for u in range(s) if u!=r]
        for choices in product(range(k),repeat=len(lanes)):
            extras=sum(1<<(u+j*p) for u,j in zip(lanes,choices))
            if all(extras&row for row in remaining):total+=1
    return total

def expression(p,k,s):
    g=k-p
    count=s*k**(s-1)
    if s>g:
        w=s-g
        count-=w*(w+1)*(k-2)**g*(k-1)**(w-1)
        if w>=2:count+=w*(w-1)*(k-2)**(g+1)*(k-1)**(w-2)
    return count

for p,k,ss in [(5,6,range(1,3)),(7,9,range(1,5)),(11,12,range(1,3))]:
    for s in ss:
        measured=direct(p,k,s)
        assert measured==expression(p,k,s)
        print('prime',p,'length',k,'remainder',s,'admissible principal-column configurations',measured)
