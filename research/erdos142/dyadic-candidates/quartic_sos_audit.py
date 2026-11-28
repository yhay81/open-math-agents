"""Exact independent row audit for the degree-four 3AP pseudodistribution."""
from fractions import Fraction as F
from itertools import combinations, permutations
from collections import Counter


def forms():
    def permuted(row):
        return Counter(permutations(row))
    aps = set(permuted((1, 1, -2, 0)))
    orbit = Counter()
    for row, weight in [((2, -1, -2, 1), F(3, 4)), ((1, 1, -1, -1), F(3, 8))]:
        for choice, count in permuted(row).items():
            orbit[choice] += weight*count
    collisions = set(permuted((1, -1, 0, 0)))
    return sorted(aps), orbit, [x for x in collisions if (x[0] or x[1]) and (x[2] or x[3])]


AP, ORBIT, COLLISION = forms()
assert len(AP) == 12 and sum(ORBIT.values()) == 27


def solve(r, s):
    # At a=0,b=1, solve r[2]*c + r[3]*d = -r[1], and similarly for s.
    det = r[2]*s[3]-r[3]*s[2]
    if det:
        return (F(r[3]*s[1]-r[1]*s[3], det), F(r[1]*s[2]-r[2]*s[1], det))
    return None


def candidates():
    systems = set(combinations(AP, 2))
    systems.update((a, t) for a in AP + COLLISION for t in ORBIT)
    # Single-vertex overlap followed by an AP in the three distinct vertices.
    systems.update((a, b) for a in AP for b in COLLISION)
    points = {(F(0), F(1))}
    for a, b in systems:
        v = solve(a, b)
        if v and v[0] != v[1]:
            points.add(tuple(sorted(v)))
    return points


def row(x, y, modulus=None):
    points = (0, 1, x, y)
    def zero(value):
        return value == 0 if modulus is None else value % modulus == 0
    def vanishes(r):
        return zero(sum(u*v for u, v in zip(r, points)))
    ti = sum(m for r,m in ORBIT.items() if vanishes(r))
    n = len(set(points))
    if n == 2:
        return (0, 0, -ti)
    if n == 3:
        a,b,c = set(points)
        edge = any(zero(a+b+c-3*mid) for mid in (a,b,c))
        return (-int(edge), int(edge), -ti)
    k = sum(vanishes(r) for r in AP)
    return (0, k-1, -ti) if k else (0,0,0)


def norm(coeffs, z):
    return sum(n*abs(a*z+b*z*z+c*z**3) for (a,b,c),n in coeffs.items())


def exact_rows():
    rational = Counter(row(*pair) for pair in candidates())
    rational.pop((0,0,0), None)
    print('Distinct coefficient triples with multiplicities:', sorted(rational.items()))
    print('Generic row polynomials')
    for inv in range(5,13):
        z=F(1,inv-1)
        print('q=1/%d'%inv, norm(rational,z))
    # Test against a direct enumeration in finite cyclic groups; exceptional small primes need not agree.
    for p in (5,7,11,13,17,23,29,31,37,43,47,53,59,67,73,83,97,131):
        # Enumerate candidate affine intersections modulo p with an independent direct AP and orbit evaluation.
        tab=Counter()
        for x,y in combinations(range(p),2):
            pts=(0,1,x,y)
            tt=F(3,8)*sum(2*((2*a-b-2*c+d)%p==0)+((a+b-c-d)%p==0)
                           for a,b,c,d in permutations(pts))
            unique=set(pts)
            hs=sum(any((sum(t)-3*mid)%p==0 for mid in t) for t in combinations(unique,3))
            if len(unique)==2: pol=(0,0,-tt)
            elif len(unique)==3: pol=(-hs,hs,-tt)
            elif hs: pol=(0,hs-1,-tt)
            else: pol=(0,0,0)
            if any(pol): tab[pol]+=1
        assert norm(tab,F(1,11)) <= F(1239,1331)
        if p>128: assert tab == rational
        print('p',p,'row at q=1/12',norm(tab,F(1,11)))


def triangle_neighbors(edge):
    a,b=edge
    return {tuple(sorted((v,c))) for c in [(a+b)/2, 2*a-b, 2*b-a] for v in edge}


def certify_eighth():
    root=(F(0),F(1))
    neighbors=triangle_neighbors(root)
    second=Counter(w for v in neighbors for w in triangle_neighbors(v))
    signatures=Counter((row(*w), int(w in neighbors), second[w]) for w in candidates()|set(second))
    z=F(1,7)
    linear=z*(1-z)
    quadratic=F(2,3)*z*z
    err=sum(n*abs(x*z + y*z*z + w*z**3 + linear*a - quadratic*b)
            for ((x,y,w),a,b),n in signatures.items())
    low=1-linear**2/(4*quadratic)
    assert (err,low,low-err)==(F(688,1029), F(71,98), F(115,2058))
    # One fixed interior base for the endpoint exact-cardinality transfer.
    z0=F(7,48)
    g0=z0*(1-z0)
    b0=F(2,3)*z0*z0
    e0=sum(n*abs(x*z0+y*z0*z0+w*z0**3+g0*a-b0*b)
           for ((x,y,w),a,b),n in signatures.items())
    assert 1-g0*g0/(4*b0)-e0==F(11,432)
    print('Prescribed-size endpoint base q=7/55; strict Schur margin:',F(11,432))
    print('Signatures including triangle adjacency and its square:', sorted(signatures.items()))
    print('Eighth-density Schur lower margin:',low-err)


def gram_identity():
    # Directly compare permutation and incidence quadratic forms over small fields.
    for p in (5,7,11):
        pairs=list(combinations(range(p),2))
        for seed in range(3):
            v={(a,b): ((17*a+13*b+seed*(a-b)**2) % 11)-5 for a,b in pairs}
            def push(a,b):
                out=[F(0)]*p
                for (i,j),w in v.items():
                    out[(a*i+b*j)%p]+=F(w,2)
                    out[(a*j+b*i)%p]+=F(w,2)
                return out
            def dot(v,w): return sum(a*b for a,b in zip(v,w))
            T=F(0)
            for e,u in v.items():
                for f,w in v.items():
                    T+=F(3,8)*u*w*sum(2*((2*a-b-2*c+d)%p==0)+((a+b-c-d)%p==0)
                                        for a,b,c,d in permutations(e+f))
            f11=push(1,1); f21=push(2,1); f2m=push(2,-1)
            d2=push(2,-2); d1=push(1,-1)
            assert T==3*(2*(dot(f21,f21)+dot(f2m,f2m)+dot(d2,d1))+dot(f11,f11)+2*dot(d1,d1))
            bvec=[sum(w for e,w in v.items() if x in {(sum(e)*pow(2,-1,p))%p,
                    (2*e[0]-e[1])%p, (2*e[1]-e[0])%p}) for x in range(p)]
            assert T>=dot(bvec,bvec)
    print('Orbit quadratic-form identities checked at p=5,7,11')


if __name__=='__main__':
    exact_rows()
    certify_eighth()
    gram_identity()
