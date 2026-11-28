"""Verify the continuum transport bound on 0.4197 <= cutoff <= 0.4212.

Run with standard Python 3. No floating-point arithmetic or imports from a
solver are needed. Polynomials are stored in ascending degree order.
"""
from fractions import Fraction as F
from functools import reduce
from math import comb, gcd, lcm
from pathlib import Path
import json

Z=()
def trim(values):
    v=list(values)
    while v and not v[-1]:
        v.pop()
    return tuple(v)
def add(p,q):
    return trim((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q))))
def scale(p,c):
    return trim(v*c for v in p)
def sub(p,q):
    return add(p,scale(q,-1))
def div(p,q):
    """Exact polynomial division over Q."""
    assert q
    r=list(map(F,p));out=[F(0)]*max(0,len(r)-len(q)+1)
    for j in range(len(out)-1,-1,-1):
        c=r[j+len(q)-1]/q[-1];out[j]=c
        for i,v in enumerate(q):
            r[j+i]-=c*v
    assert not any(r)
    return trim(out)
def denominator_clear(p):
    common=reduce(lcm,(F(v).denominator for v in p),1)
    a=[int(v*common) for v in p]
    content=reduce(gcd,a,0)
    return trim(v//content for v in a) if a else ()
def evaluate(p,t):
    v=0
    for c in reversed(p): v=v*t+c
    return v
def signed(x):
    return (x>0)-(x<0)
def remove_root(p):
    """Divide out every copy of t^2+8t-2, positive on the right side."""
    p=list(p);k=0
    while len(p)>=3:
        v=list(p);q=[0]*(len(p)-2)
        for j in range(len(q)-1,-1,-1):
            c=v[j+2];q[j]=c
            v[j+1]-=8*c;v[j]+=2*c
        if v[0] or v[1]:
            break
        p=q;k+=1
    return tuple(p),k
def no_zero(p,lo,hi):
    """Descartes certificate after t=(a+b*x)/(d*(1+x)), x in [0,infinity)."""
    common=lcm(lo.denominator,hi.denominator)
    a,b=int(lo*common),int(hi*common)
    q=[p[-1]];dpow=1
    for k,c in enumerate(p[-2::-1],1):
        v=[0]*(k+1);dpow*=common
        for i,w in enumerate(q):
            v[i]+=a*w;v[i+1]+=b*w
        for i in range(k+1):
            v[i]+=c*dpow*comb(k,i)
        q=v
    if all(w>0 for w in q):return 1
    if all(w<0 for w in q):return -1
    return 0
def sign_interval(p,side):
    """Sign on the parametric band, excluding only its algebraic endpoint."""
    if not p:return 0
    p,k=remove_root(denominator_clear(p))
    lo,hi=((F(2422,10000),F(242641,1000000)) if side=='left'
           else (F(242640,1000000),F(24314,100000)))
    def prove(a,b,remaining):
        result=no_zero(p,a,b)
        if result:return result
        assert remaining>0, ('unresolved sign',a,b)
        mid=(a+b)/2
        left=prove(a,mid,remaining-1)
        assert left==prove(mid,b,remaining-1)
        return left
    s=prove(lo,hi,12)
    return -s if side=='left' and k%2 else s

D=(2,2,-3); H=(0,4); M=(0,0,4); V=scale(sub(H,M),F(1,2)); C=scale(H,F(1,2)); HALF=scale(D,F(1,2))
def coord(v):
    a,b,c=map(F,v)
    return add(add(scale(D,a),scale(H,b)),scale(M,c))
def check_one(case,side):
    mode=case['mode']
    den=trim(case['den']);sig=sign_interval(den,side)
    assert sig
    if mode=='L':
        xb=[(Z,M,F(1,2)),(M,V,1),(C,H,1),(HALF,add(HALF,M),1)]
        sb=[(H,scale(H,2),1)]
    else:
        xb=[(Z,H,1),(HALF,add(HALF,M),F(1,2)),(add(HALF,V),add(HALF,C),1)]
        sb=[(scale(V,2),scale(H,2),1)]
    jumps={}
    def push(role,a,b,weight):
        for x,sgn in [(a,1),(b,-1)]:
            key=(role,x)
            jumps[key]=add(jumps.get(key,Z),scale(weight,sgn))
    for raw,nums in zip(case['atoms'],case['masses'],strict=True):
        a,b,c,d,e,f=map(coord,raw)
        x,y,s=sub(b,a),sub(d,c),sub(f,e)
        assert add(add(a,b),add(c,d))==add(e,f)
        assert all(sign_interval(w,side)>0 for w in (x,y,s))
        assert all(sign_interval(w,side)>=0 for w in (sub(add(x,y),s),sub(add(x,s),y),sub(add(y,s),x)))
        w=trim(nums)
        assert sign_interval(w,side)==sig, ('negative atom',raw)
        push('x',a,b,div(w,scale(x,2)))
        push('x',c,d,div(w,scale(y,2)))
        push('s',e,f,div(w,s))
    for role,bands in [('x',xb),('s',sb)]:
        for a,b,wt in bands:
            push(role,a,b,scale(den,-wt))
    assert all(not v for v in jumps.values()),'nonzero density discrepancy polynomial'
    print(mode,side,len(case['atoms']),'positive masses; all geometry and density identities verified')
def check_cutoff():
    a=F(2422,10000);b=F(24314,100000)
    q=(-2,8,1)
    # Isolate the positive root 3 sqrt(2)-4 within both Descartes enclosures.
    assert evaluate(q,F(242640,1000000))<0<evaluate(q,F(242641,1000000))
    # h(t) strictly increases for t>0 with 2+2t-3t^2>0.
    def h(t):return 4*t/evaluate(D,t)
    assert h(a)<F(4197,10000)<F(4212,10000)<h(b)
if __name__=='__main__':
    check_cutoff()
    data=json.loads(Path(__file__).with_name('six-width-global-couplings.json').read_text())
    assert set(data)=={'L-left','L-right','W-left','W-right'}
    for key,case in data.items():
        mode,side=key.split('-')
        assert case['mode']==mode
        check_one(case,side)
