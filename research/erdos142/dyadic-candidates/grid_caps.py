"""Exact search on unions of entire 1/3-cells in the three-dimensional torus."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

def open_intervals(vals):
    xs=sorted(set(vals))
    return [(a+b)/2 for a,b in zip(xs,xs[1:])]
def line_patterns(q):
    # Breaks of the line arrangement a+i*t=v and a=0,q.
    slopes={F(t,j) for j in range(1,5) for t in range(q*j+1)}
    found={}
    for t in open_intervals(slopes):
        offsets={F(0),F(q)}
        for i in range(1,5):
            for k in range(5*q+1):
                x=k-i*t
                if 0<x<q:offsets.add(x)
        for a in open_intervals(offsets):
            lifts=[(a+i*t).__floor__() for i in range(5)]
            labs=tuple(v%q for v in lifts)
            bad=(lifts[0]//q+lifts[4]//q != 2*(lifts[2]//q))
            found[labs]=found.get(labs,False) or bad
    return found

def caps(n,d):
    labels=list(product(range(3),repeat=d))
    N=len(labels)
    third=[[labels.index(tuple((-x-y)%3 for x,y in zip(a,b))) for b in labels] for a in labels]
    def recurse(chosen,remaining,pts):
        need=n-len(pts)
        if need==0:yield chosen;return
        while remaining.bit_count()>=need:
            bit=remaining & -remaining; remaining-=bit; i=bit.bit_length()-1
            nexts=remaining
            for j in pts:nexts &= ~(1<<third[i][j])
            yield from recurse(chosen|bit,nexts,pts+[i])
    yield from recurse(0,(1<<N)-1,[])
def main():
    q=3; d=3
    patt=line_patterns(q)
    print('scalar patterns',len(patt),'forbidden',sum(patt.values()),flush=True)
    bad={}
    for samples in product(patt,repeat=d):
        if not any(patt[s] for s in samples):continue
        tup=[(x*q+y)*q+z for x,y,z in zip(*samples)]
        edge=0
        for a in tup:edge |= 1<<a
        bad[edge]=1
    print('different forbidden sets',len(bad),flush=True)
    # A 9-point solution is necessarily a cap. If an included torus 3-line
    # repeats, one of its cyclic orderings violates ordinary even progression.
    # Use grouped lookup by pairs of columns to avoid scanning irrelevant edges.
    pairs={}
    for e in sorted(bad,key=int.bit_count):
        a=e&-e; rem=e^a
        if not rem: raise AssertionError('singleton forbidden')
        b=rem&-rem
        pairs.setdefault((a,b),[]).append(e)
    def witness(c):
        xs=[]
        v=c
        while v:
            bit=v&-v;xs.append(bit);v-=bit
        for i,a in enumerate(xs):
            for b in xs[i+1:]:
                for e in pairs.get((a,b),()):
                    if c&e==e:return e
        return 0
    total=0; good=[]
    for cap in caps(9,d):
        total+=1
        if not witness(cap):good.append(cap)
    # The eight-cell copy of [0,2/3)^3 is known feasible.
    cube=sum(1<<((a*3+b)*3+c) for a,b,c in product(range(2),repeat=3))
    assert witness(cube)==0
    result={'q':q,'dimension':d,'count_caps9':total,'different_forbidden_edges':len(bad),'good':good}
    (Path(__file__).parent/'grid-caps-result.json').write_text(json.dumps(result))
    print(result,flush=True)
if __name__=='__main__':main()
