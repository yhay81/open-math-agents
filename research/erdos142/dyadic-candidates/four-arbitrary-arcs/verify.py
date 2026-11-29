"""Verify the 5/9 bound on all boards with up to four arcs. Python standard library."""
from collections import Counter,deque
from itertools import product
from pathlib import Path
from zipfile import ZipFile
import json

def parts(n,k,minimum):
    if k==1:
        if n>=minimum:yield (n,)
        return
    for x in range(minimum,n-(k-1)*minimum+1):
        for rest in parts(n-x,k-1,minimum):yield (x,)+rest

def forms(s):
    s=tuple(s);k=len(s)
    reflected=tuple((s[-i%k][0],s[(-1-i)%k][1]) for i in range(k))
    return [p[j:]+p[:j] for p in (s,reflected) for j in range(k)]

def canon(s):return min(forms(s))
def key(s):return ','.join(str(a) for pair in s for a in pair)
def parse(k):
    xs=list(map(int,k.split(',')))
    return tuple(zip(xs[::2],xs[1::2]))

def families(n,cap,k):
    return {canon(tuple(zip(a,b))) for a in parts(cap,k,1) for b in parts(n-cap,k,0)}

class Union:
    def __init__(self,sites):self.root={x:x for x in sites}
    def find(self,x):
        while self.root[x]!=x:
            self.root[x]=self.root[self.root[x]];x=self.root[x]
        return x
    def join(self,x,y):self.root[self.find(y)]=self.find(x)

def coarse_proof(n,s,obj):
    assert sum(a+b for a,b in s)==n
    r=obj['r'];assert type(r)==int and r>=1
    N=n*r;group={};start=0
    for i,(size,gap) in enumerate(s):
        for x in range(start*r,(start+size-1)*r+1):group[x]=i
        start+=size+gap
    uf=Union(group);balance=Counter()
    for a,d,w in obj['steps']:
        assert all(type(z)==int for z in (a,d,w)) and 0<=a<N and 0<d<N and w>0
        row=[(a+j*d)%N for j in range(4)]
        for x,sign in zip(row,(1,-1,-1,1)):
            assert x in group
            uf.join(a,x);balance[x]+=w*sign
    assert not any(balance.values())
    edges={uf.find(x):set() for x in group}
    for x in group:
        if group.get(x+1)==group[x]:edges[uf.find(x)].add(uf.find(x+1))
        for y in range(x+1,N):
            if group.get(y)!=group[x]:break
            d=y-x;z=(y+d)%N;e=z+d
            if z in group and group.get(e)==group[z]:edges[uf.find(x)].add(uf.find(e))
    inc=Counter(v for ns in edges.values() for v in ns)
    todo=deque(v for v in edges if not inc[v]);k=0
    while todo:
        v=todo.popleft();k+=1
        for w in edges[v]:
            inc[w]-=1
            if not inc[w]:todo.append(w)
    assert k<len(edges),(n,s,'acyclic')

def split_three(s,good):
    for i,(a,b) in enumerate(s):
        for z in range(1,a):
            trial=s[:i]+((z,0),(a-z,b))+s[i+1:]
            if key(canon(trial)) in good:return True
    return False

def inherit36(s,good):
    n=18;cap=11
    for parity in (0,1):
        groups=[];start=0
        for a,b in s:
            g=list(range(start+(parity-start)%2,start+a,2))
            if g:groups.append([x//2 for x in g])
            start+=a+b
        if sum(map(len,groups))<cap:continue
        if len(groups)<=3:return True
        keep=[len(g) for g in groups]
        for i in range(4):
            omit=min(keep[i]-1,sum(keep)-cap)
            keep[i]-=omit
        for os in product(*(range(len(g)-v+1) for g,v in zip(groups,keep))):
            starts=[g[o] for g,o in zip(groups,os)]
            parent=[(v,(starts[(i+1)%4]-starts[i]-v)%n) for i,v in enumerate(keep)]
            if key(canon(parent)) in good:return True
    return False

def exceptional(n):return ((1,0),(n//3-1,0),(1,2*n//9-1),(2*n//9,2*n//9))
def extend(s,bits):
    return tuple((2*a-1+bits[2*i]+bits[2*i+1],
                  2*b+1-bits[2*i+1]-bits[(2*i+2)%8]) for i,(a,b) in enumerate(s))
def lifts(n):
    cap=5*n//9+1
    return {canon(c) for bits in product((0,1),repeat=8) for c in [extend(exceptional(n//2),bits)]
            if sum(a for a,b in c)==cap and min(b for a,b in c)>=0}

# In the last check n=72*t and t>=4. Linear forms are their coefficient of t
# and constant term. Tests certify a sign over the entire real half-line.
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def at(x,t):return x[0]*t+x[1]
def le(x,y):return x[0]<=y[0] and at(x,4)<=at(y,4)
def lt(x,y):return x[0]<=y[0] and at(x,4)<at(y,4)
def point(v):
    a,j=v
    assert 0<=a<18 and -3<=j<=3
    return (4*a+(72 if a==0 and j<0 else 0),j)
def true_ap(row):
    a,b,c,d=row
    return a!=b and (a[0]-2*b[0]+c[0])%18==0 and (b[0]-2*c[0]+d[0])%18==0 and a[1]+c[1]==2*b[1] and b[1]+d[1]==2*c[1]

def symbolic_proof(shape,obj):
    group={};pos={};intervals=[];start=(0,0)
    for a,b in shape:
        intervals.append((start,add(start,sub(a,(0,1)))));start=add(start,add(a,b))
    assert start==(72,0)
    for v in product(range(18),range(-3,4)):
        x=point(v)
        for i,(l,u) in enumerate(intervals):
            if le(l,x) and le(x,u):
                assert v not in group
                group[v]=i;pos[v]=x
    uf=Union(group);bal=Counter()
    for w,*raw in obj['balanced']:
        row=tuple(map(tuple,raw))
        assert type(w)==int and w>0 and true_ap(row) and all(v in group for v in row)
        for v,sign in zip(row,(1,-1,-1,1)):
            uf.join(row[0],v);bal[v]+=w*sign
    assert not any(bal.values())
    def strict_order(a,d):
        if group[a]==group[d] and lt(pos[a],pos[d]):return True
        for b in group:
            if group[b]!=group[a] or not lt(pos[a],pos[b]):continue
            c=((2*b[0]-a[0])%18,2*b[1]-a[1])
            if c in group and group[c]==group[d] and true_ap((a,b,c,d)) and sub(pos[b],pos[a])==sub(pos[d],pos[c]):return True
        return False
    total=Counter();strict=0
    for kind,w,*rv in obj['dual']:
        vs=tuple(map(tuple,rv))
        assert type(w)==int and w>0 and all(v in group for v in vs)
        if kind=='ap':
            assert len(vs)==4 and true_ap(vs)
            terms=[('v',x,c) for x,c in zip(vs,(1,-1,-1,1))]
        else:
            assert len(vs)==2
            a,b=vs
            if kind=='eq':
                assert uf.find(a)==uf.find(b)
                terms=[('g',a,1),('g',b,-1)]
            elif kind=='order':
                assert strict_order(a,b)
                terms=[('g',b,1),('g',a,-1)];strict+=w
            else:
                assert kind in ('lower','upper') and a[0]==b[0] and group[a]==group[b]
                h=b[1]-a[1];assert h>0 and sub(pos[b],pos[a])==(0,h)
                terms=([('v',b,1),('v',a,-1),('g',a,-h)] if kind=='lower' else
                       [('v',a,1),('v',b,-1),('g',b,h)])
                strict+=w
        for name,x,c in terms:total[name,x]+=c*w
    assert strict>0 and not any(total.values())

def verify():
    with ZipFile(Path(__file__).with_name('certificates.zip')) as z:
        def read(name):return json.loads(z.read(name))
        small=read('free4-18.json')
        for k,obj in small.items():coarse_proof(18,parse(k),obj)
        all18=families(18,11,4)
        assert len(all18)==1800 and len(small)==1797 and {parse(k) for k in small}<=all18
        assert all(split_three(s,small) for s in families(18,11,3))
        print('18: all <=3-piece cases excluded, 1797 of 1800 four-piece cases excluded.')
        prev=read('free4-36.json');all36=families(36,21,4)
        left=[s for s in all36 if not inherit36(s,small)]
        for s in left:
            if s!=exceptional(36):coarse_proof(36,s,prev[key(s)])
        assert exceptional(36) in left and len(all36)==116280
        print('36:',len(all36),'cases checked, only the specified form retained.')
        for n in (72,144):
            certs=read(f'reverse{n}.json');possible=lifts(n)
            assert len(possible)==44 and exceptional(n) in possible
            for s in possible-{exceptional(n)}:coarse_proof(n,s,certs[key(s)])
            print(n,': all 43 other lifts excluded.')
        certs=read('symbolic-cert-1152.json')
        assert len(certs)==43
        seen={}
        for bits in product((0,1),repeat=8):
            u=extend(exceptional(1152//2),bits)
            if sum(a for a,b in u)!=641 or min(b for a,b in u)<0:continue
            v=extend(exceptional(1224//2),bits)
            # Interpolate the same oriented lift at t=16 and 17. The defining
            # lengths, gaps and endpoint-bit corrections are affine for all t.
            s=tuple(tuple((y-x,x-16*(y-x)) for x,y in zip(i,j)) for i,j in zip(u,v))
            opt=min(forms(s),key=lambda f:tuple(tuple(at(x,16) for x in pair) for pair in f))
            lab=key(tuple(tuple(at(x,16) for x in pair) for pair in opt))
            if lab in seen:
                assert seen[lab]==opt
                continue
            if lab==key(exceptional(1152)):
                assert opt==(((0,1),(0,0)),((24,-1),(0,0)),((0,1),(16,-1)),((16,0),(16,0)))
            else:symbolic_proof(opt,certs[lab])
            seen[lab]=opt
        assert set(seen)==set(certs)|{key(exceptional(1152))}
        print('Every n=72t with t>=4: 43 symbolic Farkas certificates verified.')
if __name__=='__main__':verify()
