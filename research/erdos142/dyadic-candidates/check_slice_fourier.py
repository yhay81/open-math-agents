"""Numerical independent test of the exact-slice construction via cyclic Fourier blocks."""
from collections import Counter
from itertools import permutations,combinations
import sys
import numpy as np

def verify(p, D, old=1/8):
    assert 4<=D<p
    z=old/(1-old)
    orbit=Counter()
    for f,w in [((2,-1,-2,1),.75),((1,1,-1,-1),.375)]:
        for v in permutations(f):orbit[v]+=w
    offsets=np.arange(p)
    def w4(x,y,t):
        # Pair of base points (0,x) and translated pair (t,t+y).
        vals=(0,x,t,(t+y)%p)
        free=np.ones_like(t,dtype=bool)
        for a,b in combinations(vals,2):free &= (a-b)%p!=0
        for a,b,c in combinations(vals,3):
            for center in (a,b,c):free &= (a+b+c-3*center)%p!=0
        tensor=np.zeros_like(t,dtype=float)
        for (_,b,c,d),w in orbit.items():
            tensor+=w*((b*x+c*t+d*(t+y))%p==0)
        return free*(1+z*tensor)
    # Count the fourth-set shadow of each (0,1,r) by direct enumeration.
    H=np.zeros(p)
    for r in range(2,p):
        H[r]=sum(w4(1,offsets-r,np.full(p,r)))
    W=p*(p-1)*sum(H)/24
    c=D*(D-1)*(D-2)*(D-3)/(24*W)
    tr=c*H/(D-3)
    y2=D*(D-1)/(p*(p-1))
    assert abs(sum(tr)-(D-2)*y2)<1.e-8
    m=(p-1)//2
    blocks=np.empty((p,m,m),dtype=complex)
    for x in range(1,m+1):
        for y in range(1,m+1):
            row=c*w4(x,y,offsets)
            for a in {0,x,(-y)%p,(x-y)%p}:
                pts=sorted({0,x,a,(a+y)%p})
                if len(pts)==2:row[a]=y2
                else:
                    u,v,w=pts
                    row[a]=tr[(w-u)*pow(v-u,-1,p)%p]
            blocks[:,x-1,y-1]=np.fft.fft(row)
    err=np.max(abs(blocks-blocks.swapaxes(1,2).conj()))
    assert err<1.e-8,err
    smallest=min(np.linalg.eigvalsh(b)[0] for b in blocks[:m+1])
    print('p',p,'D',D,'density',D/p,'minimum raw-pair eigenvalue',smallest,'symmetry error',err,flush=True)
    return smallest

if __name__=='__main__':
    for p,D in [(67,6),(131,13),(257,26)]:
        assert verify(p,D)>-1.e-7
