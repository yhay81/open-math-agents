"""Verify finite five-arc bounds with integer arithmetic. Run beside certificates.zip."""
from itertools import product
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
import json,runpy

base=Path(__file__).resolve().parent
four=runpy.run_path(str(base.parent/'four-arbitrary-arcs'/'verify.py'))
canon=four['canon']
parts=four['parts']
coarse=four['coarse_proof']
def model_family(n):
    four=((1,0),(n//3-1,0),(1,2*n//9-1),(2*n//9,2*n//9))
    out=set()
    for j,(length,gap) in enumerate(four):
        for a in range(1,length):
            out.add(canon(four[:j]+((a,0),(length-a,gap))+four[j+1:]))
    h=n//9
    out.add(canon(((1,0),(n//6,0),(n//6,2*h),(h,0),(h,2*h-1))))
    out.add(canon(((1,0),(n//6,0),(n//6,2*h-1),(h+1,0),(h-1,2*h))))
    return out

def encode(runs,n):
    return canon([(b-a+1,(runs[(i+1)%len(runs)][0]-b-1)%n) for i,(a,b) in enumerate(runs)])
def intervals(shape):
    rr=[];a=0
    for size,gap in shape:
        rr.append((a,a+size-1))
        a+=size+gap
    return rr
def isallowed(shape,n,cap,old):
    for side in (0,1):
        r=[]
        for a,b in intervals(shape):
            l=(a+1-side)//2;u=(b-side)//2
            if l<=u:r.append((l,u))
        if not good(r,n,cap,old):return False
    return True
def good(r,n,cap,old):
    exc=sum(b-a+1 for a,b in r)-cap
    if exc<0:return True
    if len(r)<4:return False
    def visit(i,left,keep):
        if i==len(r):return left>0 or (len(keep)>=4 and encode(keep,n) in old)
        a,b=r[i]
        for drop in range(min(b-a+1,left)+1):
            if drop==b-a+1:
                if not visit(i+1,left-drop,keep):return False
            else:
                for off in range(drop+1):
                    if not visit(i+1,left-drop,keep+[(a+off,b-drop+off)]):return False
        return True
    return visit(0,exc,[])
def candidates(n,old):
    p=5*n//9+1
    # Every heavy parity may have at most two extra sites as there are at most five runs.
    parents=set()
    for shape in old:
        r=intervals(shape);k=len(r)
        for extra in range(3):
            for add in parts(extra,2*k,0):
                lifted=[(a-add[2*i],b+add[2*i+1]) for i,(a,b) in enumerate(r)]
                if any(lifted[i][1]>=lifted[(i+1)%k][0]+(n if i+1==k else 0) for i in range(k)):continue
                shape2=encode(lifted,n)
                if shape2 not in parents and good(intervals(shape2),n,p,old):parents.add(shape2)
    fine=set()
    for shape in parents:
        r=intervals(shape);k=len(r)
        for ab in product((0,1),repeat=2*k):
            rr=[(2*a-ab[2*i],2*b+ab[2*i+1]) for i,(a,b) in enumerate(r)]
            if sum(b-a+1 for a,b in rr)+5-k!=2*p-1:continue
            if any(rr[i][1]>=rr[(i+1)%k][0]+(2*n if i+1==k else 0) for i in range(k)):continue
            cand=[]
            if k==5:cand.append(encode(rr,2*n))
            else:
                for i,(a,b) in enumerate(rr):
                    end=rr[(i+1)%k][0]+(2*n if i+1==k else 0)
                    for x in range(b+1,end):
                        if x%2:
                            cand.append(encode(rr[:i+1]+[(x,x)]+rr[i+1:],2*n))
            fine.update(cand)
    checked=[s for s in sorted(fine) if isallowed(s,n,p,old)]
    return set(checked)

def check_values(n,shape,c):
    r=c['r']
    assert type(r) is int and r>0
    N=n*r
    label={}
    pos=0
    for k,(l,gap) in enumerate(shape):
        for a in range(r*pos,r*(pos+l-1)+1):
            label[a]=k
        pos+=l+gap
    def isrow(word):
        return len(word)==4 and all(v in label for v in word) and 0<(word[1]-word[0])%N and len({(b-a)%N for a,b in zip(word,word[1:])})==1
    sums=Counter()
    family=set()
    for w,*word in c['balanced']:
        assert type(w) is int and w>0 and isrow(word)
        family.update((a,b) for a in word for b in word)
        for v,t in zip(word,(1,-1,-1,1)):sums[v]+=w*t
    assert not any(sums.values())
    coeff=Counter()
    strict=False
    for kind,w,*sites in c['dual']:
        assert type(w) is int and w>0 and all(v in label for v in sites)
        if kind=='ap':
            assert isrow(sites)
            for v,t in zip(sites,(1,-1,-1,1)):coeff[v]+=w*t
            continue
        a,b=sites
        if kind=='eq':
            assert (a,b) in family
            coeff[N+a]+=w
            coeff[N+b]-=w
            continue
        strict=True
        if kind=='order':
            internal=label[a]==label[b] and a<b
            if not internal:
                assert any(a+d<N and a+d in label and label[a+d]==label[a]
                           and (a+2*d)%N in label and label[(a+2*d)%N]==label[b]
                           and (a+2*d)%N+d==b for d in range(1,N))
            coeff[N+b]+=w
            coeff[N+a]-=w
        else:
            assert kind in ('lower','upper') and label[a]==label[b] and b==a+1
            if kind=='lower':
                coeff[b]+=w;coeff[a]-=w;coeff[N+a]-=w
            else:
                coeff[a]+=w;coeff[b]-=w;coeff[N+b]+=w
    assert strict and not any(coeff.values())

def verify():
    with ZipFile(base/'certificates.zip') as z,ZipFile(base.parent/'four-arbitrary-arcs'/'certificates.zip') as fourzip:
        canon_shapes=four['families']
        prev=None
        for n in (18,36,72,144):
            all_shapes=canon_shapes(n,11,5) if n==18 else candidates(n//2,prev)
            direct=json.loads(z.read(f'{n}.json'))
            excluded=set()
            for key,c in direct.items():
                shape=four['parse'](key)
                assert shape in all_shapes
                if 'steps' in c:coarse(n,shape,c)
                else:check_values(n,shape,c)
                excluded.add(shape)
            left=all_shapes-excluded
            if n==18:
                assert len(all_shapes)==6980 and len(left)==25
                cf=json.loads(fourzip.read('free4-18.json'))
                parent4=canon_shapes(18,11,4)-{four['parse'](k) for k in cf}
            else:
                assert left==model_family(n)
                parent4={four['exceptional'](n)}
            prev=left|parent4
            print(n,len(all_shapes),'five-piece diagrams after inheritance,',len(excluded),'integer exclusions,',len(left),'unexcluded')
if __name__=='__main__':verify()
