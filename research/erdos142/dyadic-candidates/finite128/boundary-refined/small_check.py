"""Directly test the window identities and the two strengthened moment inequalities."""
from random import Random

def free(w,k,n):
    for d in range(1,(n-1)//(k-1)+1):
        a=w
        for j in range(1,k):a&=w>>(j*d)
        if a:return False
    return True

def check(w,n,k,m,d,rank):
    assert n>=2*m*d
    def bit(i):return 0 if i<1 or i>n else w>>(i-1)&1
    def geometry(l,z):return sum(1<=z+j*l<=n for j in range(d+1))
    def occ(l,z):return sum(bit(z+j*l) for j in range(d+1))
    total=w.bit_count();r=rank[m];L=d+1
    dJ=m*(r-1)*d+m*(m-1)-(r-1)*(L-rank[L])
    moment=sum((m-l)*sum(occ(l,z)**2 for z in range(1-l*d,n+1)) for l in range(1,m))
    B=sum(occ(m,z)*(rank[L]-rank[geometry(m,z)]) for z in range(1-m*d,n+1))
    border=sum((rank[L]-rank[j])*(sum(bit(i) for i in range(1,j*m+1))+
               sum(bit(i) for i in range(n-j*m+1,n+1))) for j in range(1,d+1))
    assert B==border and 2*moment<=L*dJ*total-(r-1)*B
    for l in range(1,m):
        left={v:[] for v in range(1,d+1)};right={v:[] for v in range(1,d+1)}
        for z in range(1-l*d,n+1):
            v=geometry(l,z)
            if v==d+1:continue
            (left if z<1 else right)[v].append(occ(l,z))
        for v in range(1,d+1):
            assert len(left[v])==len(right[v])==l
            assert sum(left[v])==sum(bit(i) for i in range(1,l*v+1))
            assert sum(right[v])==sum(bit(i) for i in range(n-l*v+1,n+1))
            for a in range(L+1):
                count=min(l*min(rank[v],a),rank[l*v])
                q,h=divmod(count,l)
                F=lambda x:(x-a)*(x-a-1)
                lower=(l-h)*F(q)+h*F(q+1)
                for row in [left[v],right[v]]:
                    assert sum(F(x) for x in row)>=lower
if __name__=='__main__':
    rng=Random(20261129);checks=0
    for k in (3,4,5):
        ranks=[max(w.bit_count() for w in range(1<<i) if free(w,k,i)) for i in range(12)]
        pools=[(12,3,2,range(1<<12)),(18,3,3,(rng.getrandbits(18) for _ in range(350)))]
        for n,m,d,sets in pools:
            for w in sets:
                if free(w,k,n):
                    check(w,n,k,m,d,ranks);checks+=1
    print(checks,'progression-free set and parameter combinations checked')
