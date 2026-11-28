"""Exact angular cover of upward-height-safe insertions into the signed block."""
from itertools import product, combinations_with_replacement
from signed_sumset_exact import (Q, Fr, o, one, half, root, b, R, J, U, V, G,
                                 arcs, hull, vertical, certify, eval_line, polygon_cells)


def patch_side(u):
    ell=half-b*R+b*R*u
    return arcs(True,u)[1][1], -ell


def areas():
    for s in (R,half):
        (left,right),=arcs(False,s)
        assert right-left==half
    for u in (J,U,V):
        assert sum((right-left for left,right in arcs(True,u)),o)==half
    for u in (o,J):
        (a,t),(c,d)=arcs(True,u); _,end=patch_side(u)
        # The equalities and inequalities used throughout the exceptional band.
        assert 2*d==a+c
        assert a+c<2*a<t+d
        assert 2*c<2*t-one<=2*d
        if u==o: assert 2*t-one<2*d
        assert 2*a<2*c+one<2*t
        assert d<end and end-d<d-c and 2*end<t+d


def common_cells(full_face=False):
    cells=[]
    for upper,cuts in ((False,(o,R,half)),(True,(o,J,U,V,G,R))):
        def intervals(u):
            if not upper:
                (lo,hi),=arcs(False,u)
                return ((lo,hi-(b*max(o,u-R) if full_face else o)),)
            positive,negative=arcs(True,u)
            tent=b*max(o,min(u-J,V-u))
            return (positive[0]+(tent if full_face else o),positive[1]),(negative[0]+tent,negative[1])
        for lo,hi in zip(cuts,cuts[1:]):
            for (a,z),(c,d) in zip(intervals(lo),intervals(hi)):
                assert z>=a and d>=c
                if z>a or d>c:
                    lower=lo+half if upper else lo
                    higher=hi+half if upper else hi
                    cells.append(hull([(lower,a),(lower,z),(higher,c),(higher,d)]))
    return cells


def run(ordinary_endpoints=False, common=False, midpoint=False):
    cells=common_cells(full_face=(common=='full')) if common else polygon_cells()
    poly=[]
    def add(p):
        # Work in target angular coordinates 0..1 by translating t by 1/2.
        if not p or max(x for x,y in p)<=o or min(x for x,y in p)>=one: return
        lowest=min(y for x,y in p)+half
        highest=max(y for x,y in p)+half
        for k in range(-2,3):
            if highest+k<=o or lowest+k>=one:continue
            poly.append([(x,y+half+k) for x,y in p])
    if midpoint:
        for p,q in combinations_with_replacement(cells,2):
            raw=hull([(x+z,t+w) for (x,t),(z,w) in product(p,q)])
            add(raw); add([(x-one,t) for x,t in raw])
    elif ordinary_endpoints:
        for p,q in product(cells,repeat=2):
            add(hull([(2*x-z,2*t-w) for (x,t),(z,w) in product(p,q)]))
    else:
        for p in cells: add(p)
        for p,q in combinations_with_replacement(cells,2):
            raw=hull([((x+z+one)/2,(t+w)/2) for (x,t),(z,w) in product(p,q)])
            add(raw); add([(x,y+half) for x,y in raw])
        for p,q in product(cells,repeat=2):
            add(hull([(2*x-z-one,2*t-w) for (x,t),(z,w) in product(p,q)]))
        for lo,hi in ((R,half),(half+J,half+V)):
            add([(lo,-half),(hi,-half),(hi,half),(lo,half)])
        newpatch=hull([(half+u,t) for u in (o,J) for t in patch_side(u)])
        add(newpatch)

    heights=sorted({o,one}|{x for p in poly for x,y in p if o<x<one})
    edges=[vertical(p) for p in poly]
    nodes=[]
    for a,z in zip(heights,heights[1:]):
        mid=(a+z)/2; bands=[]
        for edgeset in edges:
            relevant=[(m,c) for low,high,m,c in edgeset if low<mid<high]
            if relevant:
                assert len(relevant)==2
                bands.append(sorted(relevant,key=lambda line:eval_line(line,mid)))
        certify(bands,a,z,nodes)
    nodes.sort()
    assert nodes[0][0]==o and nodes[-1][1]==one
    assert all(r==s for (_,r,_),(s,_,_) in zip(nodes,nodes[1:]))
    print('polygons, slabs, certified subslabs, maximum chain:',len(poly),len(heights)-1,len(nodes),max(p for a,z,p in nodes))


if __name__=='__main__':
    areas()
    for label,options in (('ordinary endpoint',{'ordinary_endpoints':True}),
                          ('all midpoint sums',{'midpoint':True}),
                          ('upward-safe residual',{})):
        print(label)
        run(common='full', **options)
