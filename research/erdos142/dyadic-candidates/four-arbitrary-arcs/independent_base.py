"""Check the three- and four-arc finite bases with integer arithmetic."""
from collections import defaultdict
from itertools import combinations,product
from pathlib import Path
import json,sys

def parse(s):
    v=list(map(int,s.split(',')))
    return tuple(zip(v[::2],v[1::2]))
def canon(v):
    ref=tuple((v[-i%4][0],v[(-i-1)%4][1]) for i in range(4))
    return min(p[i:]+p[:i] for p in (v,ref) for i in range(4))
def compositions(n,k):
    for cuts in combinations(range(1,n),k-1):
        t=(0,*cuts,n)
        yield tuple(b-a for a,b in zip(t,t[1:]))
def intervals(s,r):
    ans=[];start=0
    for length,gap in s:
        ans.append(range(start*r,(start+length-1)*r+1));start+=length+gap
    return ans
def verify(s,r,words):
    n=sum(a+b for a,b in s)*r
    groups=intervals(s,r)
    sites={v for g in groups for v in g}
    parent={v:v for v in sites}
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    def join(x,y):
        parent[find(x)]=find(y)
    bal=defaultdict(int)
    for x,d,k in words:
        assert 0<=x<n and 0<d<n and type(k) is int and k>0
        for i,v in enumerate((1,-1,-1,1)):
            xx=(x+i*d)%n
            assert xx in sites
            bal[xx]+=k*v
            join(x,xx)
    assert not any(bal.values())
    vtx={find(x) for x in sites}
    adj={x:set() for x in vtx}
    colors={v:i for i,g in enumerate(groups) for v in g}
    for g in groups:
        for a in g:
            if a+1 in g:adj[find(a)].add(find(a+1))
            for b in range(a+1,g.stop):
                d=b-a;c=(b+d)%n;e=c+d
                if c in colors and e in colors and colors[c]==colors[e]:
                    adj[find(a)].add(find(e))
    while adj:
        sources=set(adj)-set().union(*adj.values())
        if not sources:return
        for x in sources:del adj[x]
    raise ValueError(('no strict cycle',s,r))
def read(dir,name):
    return {parse(k):v for k,v in json.loads((dir/name).read_text()).items()}
def children(old,q):
    # At a dense parity at most 1 point surplus; restore either endpoint.
    m=2*q
    ans=set()
    for s in old:
        coarse={s}
        for i in range(4):
            for left in (True,False):
                j=(i-1)%4 if left else i
                if s[j][1]==0:continue
                v=list(map(list,s));v[i][0]+=1;v[j][1]-=1
                coarse.add(tuple(map(tuple,v)))
        for v in coarse:
            seg=intervals(v,1)
            for bits in product((0,1),repeat=8):
                l=[2*g.start-b for g,b in zip(seg,bits[::2])]
                r=[2*(g.stop-1)+b for g,b in zip(seg,bits[1::2])]
                t=tuple((z-x+1,y-z-1) for x,z,y in zip(l,r,l[1:]+[l[0]+m]))
                if min(gap for _,gap in t)<0 or sum(a for a,b in t)!=5*m//9+1:continue
                ans.add(canon(t))
    # Remove if any parity admits a nonsurviving minimum truncation;
    # a parity with ≤3 arcs is impossible by descent to the independent 18-grid.
    keep=set()
    for s in ans:
        ok=True
        for p in (0,1):
            seg=[[i//2 for i in g if i%2==p] for g in intervals(s,1)]
            h=sum(map(len,seg))-(5*q//9+1)
            if h<0:continue
            if min(map(len,seg))==0: ok=False;break
            assert h<=1
            for group in (range(4) if h else [-1]):
                for left in (0,1):
                    ls=[a[:] for a in seg]
                    if h:
                        if len(ls[group])==1:continue
                        ls[group].pop(0 if left else -1)
                    t=canon(tuple((len(a),(b[0]-a[-1]-1)%q) for a,b in zip(ls,ls[1:]+ls[:1])))
                    if t not in old:ok=False;break
                if not ok: break
            if not ok:break
        if ok:keep.add(s)
    return keep

def three():
    families={}
    for base in ([(0,9)],[(0,6),(6,6),(12,6)],[(0,2),(2,8),(4,2)]):
        for shift in range(18):
            for unit in (1,5,7,11,13,17):
                triples=[((shift+a*unit)%18,(d*unit)%18,1) for a,d in base]
                sup=frozenset((x+i*d)%18 for x,d,_ in triples for i in range(4))
                families[sup]=triples
    count=0
    for a in compositions(11,3):
        for b in compositions(10,3):
            shape=tuple(zip(a,[x-1 for x in b]))
            sites={v for g in intervals(shape,1) for v in g}
            rows=[w for sup,ws in families.items() if sup<=sites for w in ws]
            verify(shape,1,rows)
            count+=1
    assert count==1620
    print('three arcs at 18',count)

def main(folder):
    three()
    base=read(folder,'free4-18.json')
    candidates={canon(tuple(zip(a,tuple(x-1 for x in b)))) for a in compositions(11,4) for b in compositions(11,4)}
    assert len(candidates)==1800
    for q,name in ((18,'free4-18.json'),(36,'free4-36.json'),(72,'reverse72.json'),(144,'reverse144.json')):
        cert=read(folder,name) if q!=18 else base
        for s in candidates&cert.keys():
            o=cert[s];verify(s,o['r'],o['steps'])
        old=candidates-cert.keys()
        print(q,len(candidates),len(candidates)-len(old),len(old))
        assert len(old)==(3 if q==18 else 1)
        if q>=36:assert next(iter(old))==((1,0),(q//3-1,0),(1,2*q//9-1),(2*q//9,2*q//9))
        if q<144:candidates=children(old,q)
if __name__=='__main__':main(Path(sys.argv[1]))
