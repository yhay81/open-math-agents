"""Directly check transitions, integer peak bounds and their joint moment inequality."""
from random import Random
from fractions import Fraction

def ranks(k,end):
    out=[0]
    for n in range(1,end+1):
        best=0
        for w in range(1<<n):
            if w.bit_count()<=best:continue
            if all(not ((w&(w>>d)&(w>>(2*d))) if k==3 else
                        (w&(w>>d)&(w>>(2*d))&(w>>(3*d))) if k==4 else
                        (w&(w>>d)&(w>>(2*d))&(w>>(3*d))&(w>>(4*d))))
                   for d in range(1,(n-1)//(k-1)+1)):best=w.bit_count()
        out.append(best)
    return out

def ceilings(a,b):return -((-a)//b)

def test(A,k,n,m,D,U):
    r=U[m];L=D+1;S=len(A)
    F=lambda j:j*(r-j)
    inverse=lambda q:next((j for j,u in enumerate(U) if u>=q),len(U))
    B=[]
    for h in range(r+1):
        weights=[j*(r-j-1) for j in range(h)]
        widths=[sum(w>=e for w in weights) for e in range(1,max(weights,default=0)+1)]
        B.append(2*(sum(weights)+sum(inverse(q)-q for q in widths)))
    C=max(Fraction(B[r]-B[h],r-h) for h in range(r))
    extra=0
    for t in range(1,D+1):
        maxima=[];Ptotal=TV=surplus=0
        for c in range(t):
            H=[sum(x+j*t in A for j in range(m))
               for x in range(c-(m+1)*t,n+t+1,t)]
            assert H[0]==H[-1]==0 and max(H)<=r
            h=max(H);maxima.append(h)
            host=sum(x%t==c for x in range(1,n+1))
            if host>=m-1:
                assert sum(H)<=((host+m-1)*h-2*sum(max(0,h-U[v]) for v in range(1,m)))
            total=sum(F(x) for x in H)
            changes=sum(abs(a-b) for a,b in zip(H,H[1:]))
            assert 2*total-(r-1)*changes>=2*B[h]
            Ptotal+=total;TV+=changes;surplus+=B[h]
        floor_peak=ceilings(m*S,ceilings(n,t)+m-1)
        I=[v for v in range(1,m) if U[v]<=r-1]
        denominator=ceilings(n,t)+m-1-2*len(I)
        if n//t>=m-1 and denominator>0:
            floor_peak=max(floor_peak,ceilings(m*S-2*t*sum(U[v] for v in I),denominator))
        assert sum(maxima)>=floor_peak
        floor_surplus=max(0,ceilings(t*B[r]*C.denominator-C.numerator*(r*t-floor_peak),C.denominator))
        assert 2*Ptotal-(r-1)*TV>=2*surplus>=2*floor_surplus
        extra+=2*(L-t)*floor_surplus
    def window(step,z):return sum(z+step*j in A for j in range(L))
    moment=sum((m-step)*sum(window(step,z)**2 for z in range(1-D*step,n+1))
               for step in range(1,m))
    boundary=0
    for z in range(1-m*D,n+1):
        v=sum(1<=z+m*j<=n for j in range(L))
        boundary+=window(m,z)*(U[L]-U[v])
    coeff=m*(r-1)*D+m*(m-1)-(r-1)*(L-U[L])
    assert 2*moment+(r-1)*boundary+extra<=L*coeff*S
    return extra>0

random=Random(142115);tests=positive=0
for k in (3,4,5):
    U=ranks(k,9)
    for n,m,D in ((12,4,3),(25,6,4),(49,8,3)):
        for trial in range(120):
            order=list(range(1,n+1));random.shuffle(order);A=set()
            for x in order:
                if random.random()<0.15:continue
                B=A|{x}
                if all(not all(a+j*d in B for j in range(k))
                       for d in range(1,(n-1)//(k-1)+1) for a in range(max(1,x-(k-1)*d),min(x,n-(k-1)*d)+1)):
                    A=B
            positive+=test(A,k,n,m,D,U);tests+=1
print(tests,'direct finite moment checks, with a strictly positive lower-bound correction in',positive)
