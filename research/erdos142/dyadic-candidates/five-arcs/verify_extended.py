"""Two further dyadic grid levels, with exact signed certificates on rational stencils."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
from zipfile import ZipFile
import json
import runpy

here = Path(__file__).resolve().parent
previous = runpy.run_path(str(here / "verify.py"))
canonical = previous["encode"]
family = previous["model_family"]
Union = previous["four"]["Union"]
stencils = ((18,3),(18,7),(36,3),(36,7),(18,11),(72,3))

def parent_boards(n):
    # Coordinates on the n/2 grid. The previous level has the two shapes below
    # and the four-arc board with a cut in either nonsingleton piece.
    h = (n//2)//9
    core = ((0,0),(1,3*h-1),(3*h,3*h),(5*h,7*h-1))
    yield core
    for i in (1,3):
        a,b = core[i]
        for cut in range(a,b):
            yield core[:i]+((a,cut),(cut+1,b))+core[i+1:]
    for gap, length in ((2*h,h),(2*h-1,h+1)):
        low = 3*h + gap + 1
        yield ((0,0),(1,3*h//2),(1+3*h//2,3*h),
               (low,low+length-1),(low+length,low+2*h-1))

def lifted_boards(n):
    for coarse in parent_boards(n):
        k = len(coarse)
        for bits in product((0,1), repeat=2*k):
            rr = tuple((2*a-bits[2*i],2*b+bits[2*i+1]) for i,(a,b) in enumerate(coarse))
            if sum(b-a+1 for a,b in rr)+5-k != 5*n//9+1:
                continue
            after = [a for a,b in rr[1:]]+[rr[0][0]+n]
            if any(b>=c for (_,b),c in zip(rr,after)):
                continue
            if k==5:
                yield rr
            else:
                for i,((_,b),c) in enumerate(zip(rr,after)):
                    for x in range(b+1,c):
                        if x%2:
                            yield rr[:i+1]+((x,x),)+rr[i+1:]

def encode_stencil(n, rr, q, radius):
    assert n%q==0 and 2*radius<n//q
    code = bytearray()
    for a in range(q):
        for j in range(-radius,radius+1):
            x = a*(n//q)+j
            matches = [3*i+w+2 for i,(lo,hi) in enumerate(rr) for w in (-1,0,1) if lo<=x+w*n<=hi]
            assert len(matches)<=1
            code.append(matches[0] if matches else 0)
    return bytes(code)

def validate(n,q,radius,code,cert):
    sites = {}
    charts = {}
    for i,z in enumerate(code):
        if z:
            a,j = divmod(i,2*radius+1)
            j -= radius
            label,w = divmod(z-1,3)
            x = a*(n//q)+j
            assert x%n not in sites
            sites[x%n]=(a,j)
            charts[a,j]=(label,x+(w-1)*n)
    def loc(v):
        return (v[0]*(n//q)+v[1]) % n
    def ap(word):
        xs = tuple(map(loc,word))
        return len(xs)==4 and len({(y-x)%n for x,y in zip(xs,xs[1:])})==1 and xs[0]!=xs[1]
    uf=Union(charts)
    total=Counter()
    for w,*pts in cert['balanced']:
        word=tuple(map(tuple,pts))
        assert type(w) is int and w>0 and ap(word)
        for x,c in zip(word,(1,-1,-1,1)):
            assert x in charts
            total[x]+=w*c
            uf.join(word[0],x)
    assert not any(total.values())
    def ordered(a,d):
        la,xa=charts[a]
        ld,xd=charts[d]
        if la==ld and xa<xd:
            return True
        for b,(lb,xb) in charts.items():
            if la!=lb or xb<=xa:
                continue
            h=xb-xa
            c=sites.get((loc(a)+2*h)%n)
            if c is not None and charts[c]==(ld,xd-h) and ap((a,b,c,d)):
                return True
        return False
    coeff=Counter()
    strict=0
    for kind,w,*raw in cert['dual']:
        vs=tuple(map(tuple,raw))
        assert type(w) is int and w>0 and all(v in charts for v in vs)
        if kind=='ap':
            assert ap(vs)
            terms=[('value',x,c) for x,c in zip(vs,(1,-1,-1,1))]
        else:
            a,b=vs
            if kind=='eq':
                assert uf.find(a)==uf.find(b)
                terms=[('slope',a,1),('slope',b,-1)]
            elif kind=='order':
                assert ordered(a,b)
                terms=[('slope',b,1),('slope',a,-1)]
                strict+=w
            else:
                assert kind in ('lower','upper') and charts[a][0]==charts[b][0]
                h=charts[b][1]-charts[a][1]
                assert h>0 and a[0]==b[0] and h==b[1]-a[1]
                if kind=='lower':
                    terms=[('value',b,1),('value',a,-1),('slope',a,-h)]
                else:
                    terms=[('value',a,1),('value',b,-1),('slope',b,h)]
                strict+=w
        for typ,x,c in terms:
            coeff[typ,x]+=w*c
    assert strict>0 and not any(coeff.values())

def audit(db, check=True):
    used=set()
    for n in (288,576):
        known=family(n)
        assert {canonical(x,n//2) for x in parent_boards(n) if len(x)==5}==family(n//2)
        seen=set()
        left=set()
        for index,rr in enumerate(lifted_boards(n),1):
            shape=canonical(rr,n)
            if shape in known:
                left.add(shape)
                continue
            for q,r in stencils:
                if 2*r>=n//q:
                    continue
                code=encode_stencil(n,rr,q,r)
                key=f'{q}/{r}/'+sha256(code).hexdigest()
                if key in db:
                    if key not in seen and check:
                        validate(n,q,r,code,db[key])
                    seen.add(key)
                    used.add(key)
                    break
            else:
                raise AssertionError((n,rr))
        assert left==known
        print(f'{n} grid sites: {index} oriented lifts, {len(seen)} distinct proofs, {len(left)} unexcluded canonical diagrams.',flush=True)
    return used

if __name__=='__main__':
    with ZipFile(here/'extended.zip') as archive:
        db=json.loads(archive.read('certificates.json'))
    assert audit(db)==set(db)
