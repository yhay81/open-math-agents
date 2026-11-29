"""Audit all symbolic diagrams for n=18c and real c>=16 (grids use integer c)."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json

# u*c+v, in the lexicographic ordering valid on the whole half-line.
# An undecided sign is a verification failure.
C=16
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def const(z): return (0,z)
def sign(x):
    if x[0]==0: return (x[1]>0)-(x[1]<0)
    assert (x[0]*C+x[1])*x[0]>0,x
    return 1 if x[0]>0 else -1
def less(x,y): return sign(sub(x,y))<0
def compare(x,y):
    for a,b in zip(x,y):
        v=sign(sub(a,b))
        if v: return v
    return 0
def shape_key(pairs):
    reflect=tuple((pairs[-i%4][0],pairs[(-i-1)%4][1]) for i in range(4))
    shifts=(p[i:]+p[:i] for p in (pairs,reflect) for i in range(4))
    best=None
    for shift in shifts:
        v=tuple(z for row in shift for z in row)
        if best is None or compare(v,best)<0: best=v
    return best

def candidates():
    starts=[(0,0),(0,2),(6,0),(10,0)]
    ends=[(0,0),(6,-2),(6,0),(14,-2)]
    ans=set()
    for bits in product((0,1),repeat=8):
        left=[sub(s,const(b)) for s,b in zip(starts,bits[::2])]
        right=[add(s,const(b)) for s,b in zip(ends,bits[1::2])]
        sizes=[add(sub(r,l),const(1)) for l,r in zip(left,right)]
        gaps=[sub(sub(l,r),const(1)) for r,l in zip(right,left[1:]+[add(left[0],(18,0))])]
        if any(sign(g)<0 for g in gaps): continue
        if (sum(x for x,_ in sizes),sum(y for _,y in sizes))!=(10,1): continue
        ans.add(shape_key(tuple(zip(sizes,gaps))))
    return ans
def grid(x):
    a,j=x
    assert 0<=a<18 and -3<=j<=3
    return (18 if a==0 and j<0 else a,j)
def step(site,d,l,i):
    return ((site[0]+d*i)%18,site[1]+l*i)
def progression(word):
    d=(word[1][0]-word[0][0])%18
    l=word[1][1]-word[0][1]
    return bool(d or l) and all(x==step(word[0],d,l,i) for i,x in enumerate(word))
def audit(key,cert):
    bounds=[]
    x=(0,0)
    for size,gap in zip(key[::2],key[1::2]):
        bounds.append((x,sub(add(x,size),const(1))))
        x=add(add(x,size),gap)
    assert x==(18,0)
    label={}
    for a in range(18):
        for j in range(-3,4):
            u=(a,j);x=grid(u)
            for i,(lo,hi) in enumerate(bounds):
                if not less(x,lo) and not less(hi,x):
                    assert u not in label
                    label[u]=i
    same=defaultdict(set)
    height=defaultdict(int)
    for k,*w in cert['balanced']:
        w=list(map(tuple,w))
        assert type(k) is int and k>0 and progression(w) and len({j for _,j in w})==1 and all(x in label for x in w)
        for x,s in zip(w,(1,-1,-1,1)):
            height[x]+=s*k
            same[x].update(w)
    assert not any(height.values())
    def secant(x,y):
        for d in range(18):
            if (y[1]-x[1])%3:continue
            l=(y[1]-x[1])//3
            w=[step(x,d,l,i) for i in range(4)]
            if w[-1]!=y or any(u not in label for u in w): continue
            if label[x]!=label[w[1]] or label[y]!=label[w[2]]:continue
            h=sub(grid(w[1]),grid(x))
            if sign(h)>0 and h==sub(grid(y),grid(w[2])): return True
        return False
    dual=defaultdict(int);strict=0
    for kind,k,*w in cert['dual']:
        assert type(k) is int and k>0
        w=list(map(tuple,w)); assert all(x in label for x in w)
        def v(x,c):dual['v',x]+=k*c
        def g(x,c):dual['g',x]+=k*c
        if kind=='ap':
            assert progression(w)
            for x,z in zip(w,(1,-1,-1,1)):v(x,z)
        else:
            x,y=w
            if kind=='eq':
                assert y in same[x]
                g(x,1);g(y,-1)
            elif kind=='order':
                assert (label[x]==label[y] and less(grid(x),grid(y))) or secant(x,y),(x,y)
                g(y,1);g(x,-1);strict+=1
            elif kind in ('lower','upper'):
                h=y[1]-x[1]
                assert x[0]==y[0] and h>0 and sub(grid(y),grid(x))==(0,h) and label[x]==label[y]
                if kind=='lower':v(y,1);v(x,-1);g(x,-h)
                else:v(x,1);v(y,-1);g(y,h)
                strict+=1
            else: raise ValueError(kind)
    assert not any(dual.values()) and strict>0

if __name__=='__main__':
    import sys
    certs=json.loads(Path(sys.argv[1]).read_text())
    c0=64
    all_shapes=candidates()
    assert len(all_shapes)==44
    survivor=(const(1),const(0),(6,-1),const(0),const(1),(4,-1),(4,0),(4,0))
    assert survivor in all_shapes
    for key in all_shapes-{survivor}:
        s=','.join(str(a*c0+b) for a,b in key)
        audit(key,certs[s])
    assert len(certs)==43
    print('44 symbolic children; all 43 nonexceptional Farkas certificates hold for n=18c, c>=16.')
