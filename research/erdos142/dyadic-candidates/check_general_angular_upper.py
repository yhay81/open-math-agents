"""Upper bound for two arbitrary open angular arcs with the specified lifts."""
from functools import cache
from itertools import combinations, product
from math import gcd


def dot(row,point):
    return sum(x*y for x,y in zip(row,point))


def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])


def normalize(v):
    d=gcd(*v)
    return tuple(t//d for t in v) if d else tuple(v)


@cache
def cross3(a,b,c):
    cols=list(zip(a,b,c))
    d=det(*cols[:3])
    if not d:return None
    vals=[-det(*(cols[3] if i==j else cols[i] for i in range(3))) for j in range(3)]
    sign=1 if d>0 else -1
    return normalize(tuple(sign*v for v in [*vals,d]))


def intersection(rows,extras=None):
    triples=(combinations(rows,3) if extras is None else ((a,b,extras) for a,b in combinations(rows[:-1],2)))
    pts=set()
    for a,b,c in triples:
        pt=cross3(*sorted((a,b,c)))
        if pt and all(dot(row,pt)<=0 for row in rows):pts.add(pt)
    return pts


def clauses(exclude_nonzero_equal):
    cols=[(-1,0),(3,-1),(-3,3),(1,-3),(0,1)]
    normals=[(s*y,-s*x) for x,y in cols for s in (1,-1)]
    out=set()
    upper_witnesses={
        ((0,1,1,1,0),(-1,1)), ((0,0,1,0,0),(-1,1)),
        ((0,0,0,1,0),(-1,3)), ((0,0,0,1,1),(-1,2)),
    }
    for bit in product(range(2),repeat=5):
        carry=[sum(k*v[j] for k,v in zip(bit,cols)) for j in range(2)]
        for b in product(range(-3,4),repeat=2):
            if b==(0,0) or b[1]<b[0] or any((x+y)%4 for x,y in zip(b,carry)):continue
            if b[0]==b[1] and not exclude_nonzero_equal:
                continue
            if not exclude_nonzero_equal and (bit,b) not in upper_witnesses:
                continue
            clause=[]
            for u,v in normals:
                zw=[u*x+v*y for x,y in cols]
                ap=sum(max(z,0) for k,z in zip(bit,zw) if not k)
                aq=sum(max(z,0) for k,z in zip(bit,zw) if k)
                ad=sum(z for k,z in zip(bit,zw) if k)
                clause.append(normalize((4*ap,4*aq,4*ad,-u*b[0]-v*b[1])))
            out.add(tuple(sorted(set(clause))))
    return sorted(out)


def check_upper(which):
    # Arc representatives [0,p] and [d,d+q]. Their total span w is the
    # maximum of p,q,d+q,p-d. Every row is a*x+b*y+c*z+e <= 0.
    spans=[(1,0,0),(0,1,0),(0,1,1),(1,0,-1)]
    box=[(4*a,4*b,4*c,-1) for a,b,c in spans]+[(-1,0,0,0),(0,-1,0,0)]
    # Closure of the strict violating region: 3p+3q-2w >= 1/4.
    forbidden=([(8*a-12,8*b-12,8*c,1) for a,b,c in spans]
               if which==1 else [(-23,-24,0,5)])
    base=tuple(box+forbidden)
    work=clauses(False)
    nodes=0
    def walk(rows,pts,pending):
        nonlocal nodes
        nodes+=1
        # For a convex polytope, all four can be strict iff for each one
        # at least one vertex is strict; average those witnesses.
        if not pts or any(all(dot(f,p)==0 for p in pts) for f in forbidden):
            return
        residual=[]
        chosen=None
        for c in pending:
            viable=[]
            all_pass=False
            for r in c:
                sides=[dot(r,p) for p in pts]
                if max(sides)<=0:
                    all_pass=True
                    break
                if min(sides)<=0:viable.append(r)
            if all_pass:continue
            if not viable:return
            residual.append(c)
            if chosen is None or len(viable)<len(chosen[1]):
                chosen=(c,viable)
        assert chosen is not None,('continuous counterexample polytope',pts)
        c,viable=chosen
        remaining=[v for v in residual if v!=c]
        for row in viable:
            new=tuple([*rows,row])
            kept={p for p in pts if dot(row,p)<=0}
            kept.update(intersection(new,row))
            walk(new,kept,remaining)
    walk(base,intersection(base),work)
    print('angular separation clauses',len(work),'exact polytope nodes',nodes,
          ('certified 3p+3q-2w <= 1/4' if which==1 else 'certified 23p+24q <= 5'))


def check_lower():
    # Homogeneous coordinates for (p,q,d); all interval endpoints are affine
    # along each segment, so a common separating halfspace at both ends
    # excludes the forbidden word throughout that segment.
    vertices=[(0,0,0,1), (1,1,0,16), (12,1,0,60), (20,0,1,92)]
    tests=clauses(True)
    for a,b in zip(vertices,vertices[1:]):
        assert all(any(dot(rule,a)<=0 and dot(rule,b)<=0 for rule in clause)
                   for clause in tests)
    print('three lower segments verified against all',len(tests),'separation clauses')


if __name__=='__main__':
    check_upper(1)
    check_upper(2)
    check_lower()
