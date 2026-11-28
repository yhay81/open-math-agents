"""Exact propagation of affine slopes on supports of optimal dual measures."""
import json
from fractions import Fraction as F
from pathlib import Path
from signed_sumset_exact import Q,o,one,root
h=(6+2*root)/21
def merge(vals):
    out=[]
    for a,b in sorted(vals):
        if a>=b: continue
        if out and a<out[-1][1]:
            out[-1]=(out[-1][0],max(out[-1][1],b))
        elif not out or (a,b)!=out[-1]:out.append((a,b))
    return out
def inter(left,right):
    return merge([(max(a,c),min(b,d)) for a,b in left for c,d in right if max(a,c)<min(b,d)])
def extended(mode,limit=8):
    atoms=[tuple(Q(F(x))+h*F(y) for x,y in a) for a in json.loads(Path(__file__).with_name('six-width-transport-'+mode.lower()+'.json').read_text())]
    affine={'F':[],'G':[]}
    flats=[]
    strict=[]
    for i,(a,b,c,d,e,f) in enumerate(atoms):
        x,y,s=b-a,d-c,f-e
        if min(x+y-s,x+s-y,y+s-x)>o:
            strict.append((i,[('F',a,b),('F',c,d),('G',e,f)]))
            affine['F'] += [(a,b),(c,d)]
            affine['G'].append((e,f))
        else:
            if x+y==s: slope=y; intercept=c
            else: slope=-y; intercept=d
            maps=[('F',a,x),('F',intercept,slope),('G',a+intercept,x+slope)]
            assert sorted([maps[2][1],maps[2][1]+maps[2][2]])==[e,f]
            flats.append(maps)
    # Overlaps of strict atoms link their common affine slopes.
    reached={strict[0][0]}
    while True:
        nxt=reached|{i for i,sites in strict for j,others in strict if j in reached and any(r==s and max(a,c)<min(b,d) for r,a,b in sites for s,c,d in others)}
        if reached==nxt:break
        reached=nxt
    print(mode,'strict atoms',len(strict),'connected',len(reached))
    assert len(reached)==len(strict)
    for r in affine:affine[r]=merge(affine[r])
    for k in range(limit):
        new={r:list(xx) for r,xx in affine.items()}
        for maps in flats:
            good=[]
            for r,a,s in maps:
                its=[]
                for x,y in affine[r]:
                    c,d=sorted(((x-a)/s,(y-a)/s))
                    if max(c,o)<min(d,one):its.append((max(c,o),min(d,one)))
                good.append(merge(its))
            for i,(r,a,s) in enumerate(maps):
                for l,u in inter(good[(i+1)%3],good[(i+2)%3]):
                    new[r].append(tuple(sorted((a+l*s,a+u*s))))
        new={r:merge(xx) for r,xx in new.items()}
        if new==affine:break
        affine=new
    v=1-2*h;c=h/2;m=5*h-2;half=one/2
    required=({'F':[(o,v),(c,h),(half,half+m)],'G':[(h,2*h)]} if mode=='L' else
              {'F':[(o,h),(half,half+m),(half+v,half+c)],'G':[(2*v,2*h)]})
    assert affine==required
    endpoint_pairs=set()
    for a,b,d,e,_,_ in atoms:
        i=next(i for i,(l,r) in enumerate(affine['F']) if l<=a and b<=r)
        j=next(i for i,(l,r) in enumerate(affine['F']) if l<=d and e<=r)
        endpoint_pairs.add(tuple(sorted((i,j))))
    required_pairs=({(0,1),(0,2),(1,1),(1,2)} if mode=='L' else {(0,0),(0,1),(0,2)})
    assert endpoint_pairs==required_pairs
    print('round',k,'coverage and intercept incidences passed exactly')
    for r,xx in affine.items():
        print(r,[(round(float(a),7),round(float(b),7)) for a,b in xx])
    return affine
if __name__=='__main__':
    for m in 'LW':extended(m)
