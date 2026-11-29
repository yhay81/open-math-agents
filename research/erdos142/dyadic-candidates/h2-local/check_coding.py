"""Check the 29 residue maps and the translation identities independently."""
from itertools import product

def spacing(r):
    z=min(r,29-r)
    if z in (1,2,4):
        return 3
    if z==3:
        return 4
    if z in (13,14):
        return 2
    return 1

labels=sorted(sum(a*3**i for i,a in enumerate(t)) for t in product(range(2),repeat=5))[:29]
assert not any(a<c and 2*b==a+c for a,b,c in product(labels,repeat=3))
patterns=[]
for r in range(29):
    s=spacing(r)
    offsets={start+i*s for start in (0,r) for i in range(3)}
    residues={a%29 for a in offsets}
    assert len(residues)==len(offsets)==(6 if r else 3)
    assert not any(all((a+j*d)%29 in residues for j in range(4)) for a in residues for d in range(1,29))
    patterns.append(offsets)
assert sum(map(len,patterns))==171
b=200
W=29*b+40
G=2*W+1
lookup={}
for r,offsets in enumerate(patterns):
    for i in range(b):
        for a in offsets:
            x=1+G*labels[r]+29*i+a
            assert x not in lookup and 1<=x<=8000*b
            lookup[x]=i
trials=0
for d in range(1,29*b//2):
    h,r=divmod(d,29)
    s=spacing(r)
    for i in (0,1,b-h-1):
        x=1+G*labels[r]+29*i
        assert [lookup[x+e+j*s] for e in (0,d) for j in range(3)]==[i]*3+[i+h]*3
        trials+=1
print('29 cyclic patterns,',len(lookup),'distinct physical sites and',trials,'coded translations verified')
