"""Verify kappa_3(7)=kappa_3(8)=1/2 with standard Python 3.10+.

The recursive proof searches possible monochromatic APs for a chosen coloring,
instead of generating every incidence pattern.
"""
from functools import cache, reduce
from itertools import combinations
from math import gcd


def verify_colorability(t):
    d=t-1
    triples=list(combinations(range(t),3))
    rows=[tuple(int(i<=s<j)-int(j<=s<k) for s in range(d)) for i,j,k in triples]
    full=(1<<len(rows))-1
    mono=[]
    for red in range(1<<(t-1)):
        bits=[(red>>i)&1 for i in range(t)]
        mono.append(sum(1<<e for e,(i,j,k) in enumerate(triples) if bits[i]==bits[j]==bits[k]))

    @cache
    def evaluate(v):
        vals=tuple(sum(a*b for a,b in zip(v,row)) for row in rows)
        pos=sum(1<<i for i,f in enumerate(vals) if f>0)
        neg=sum(1<<i for i,f in enumerate(vals) if f<0)
        supp=sum(1<<i for i,a in enumerate(v) if a)
        return vals,pos,neg,supp

    def cut(cone,i):
        positives=[];negatives=[];candidate=set()
        for v in cone:
            val=evaluate(v)[0][i]
            if val>0:positives.append((v,val))
            elif val<0:negatives.append((v,val))
            else:candidate.add(v)
        assert positives and negatives
        for x,v in positives:
            for y,w in negatives:
                z=tuple(v*b-w*a for a,b in zip(x,y))
                div=gcd(*z)
                candidate.add(tuple(a//div for a in z))
        # A nonnegative vector is an extreme ray of a linear kernel iff its
        # support is inclusion-minimal among nonzero feasible supports.
        supports={v:evaluate(v)[3] for v in candidate}
        return tuple(sorted(v for v,s in supports.items()
                            if not any(o!=s and (o&s)==o for o in supports.values())))

    visited=set()
    leaves=0
    def prove(cone):
        nonlocal leaves
        pos=reduce(int.__or__,(evaluate(v)[1] for v in cone),0)
        neg=reduce(int.__or__,(evaluate(v)[2] for v in cone),0)
        forced=full^(pos|neg)
        if forced in visited:return
        visited.add(forced)
        possible=pos&neg
        # Any integer realization not properly colored by the chosen coloring
        # must make one of its remaining monochromatic forms zero.
        choices=[bad&possible for bad in mono if not bad&forced]
        assert choices,('non-colorable forced mask',forced)
        branch=min(choices,key=int.bit_count)
        if branch==0:leaves+=1
        while branch:
            bit=branch&-branch
            branch-=bit
            prove(cut(cone,bit.bit_length()-1))
    prove(tuple(tuple(int(i==j) for j in range(d)) for i in range(d)))
    print(t,'points:',len(visited),'distinct cone states,',leaves,'uniform color leaves')
    return len(visited)


def edges(points):
    return [sum(1<<v for v in (i,j,k)) for i,j,k in combinations(range(len(points)),3)
            if points[i]+points[k]==2*points[j]]


def lower_witness():
    points=[0,2,3,4,5,6,8]
    weights=[1,1,1,2,1,1,1]
    good=[s for s in range(1<<len(points)) if all(e&s!=e for e in edges(points))]
    assert max(sum(w for i,w in enumerate(weights) if s>>i&1) for s in good)==4
    assert sum(weights)==8
    red,blue=1+2+16+32,4+8+64
    assert red in good and blue in good and red^blue==(1<<len(points))-1
    assert all(any(s&e in (0,e) for e in edges(range(9))) for s in range(1<<8))
    print('seven-point extremal weights and nine-point Ramsey example passed')


if __name__=='__main__':
    for t in (7,8):verify_colorability(t)
    lower_witness()
