"""Finite spectral checks of the single globally consistent quintic table.
Requires NumPy. This numerical test supplements the uniform proof in QuinticSOS.md.
"""
import itertools
import sys
from functools import lru_cache

import numpy as np


def check(p, q, multiplier):
    root = 0
    z = q/(1-q)
    sigma = np.sqrt(q*(1-q))
    repeat = (1-2*q)/sigma
    vertices = range(p)

    @lru_cache(None)
    def progression(points):
        a,b,c = points
        return ((2*a-b-c) % p == 0 or (2*b-a-c) % p == 0 or (2*c-a-b) % p == 0)

    @lru_cache(None)
    def orbit(points):
        return sum(((2*a-b-2*c+d)%p == 0) + ((a+b-c-d)%p == 0)
                   for a,b,c,d in itertools.permutations(points))/8

    @lru_cache(None)
    def raw(points):
        if any(progression(triple) for triple in itertools.combinations(points,3)):
            return 0.
        return q**len(points)*(1+multiplier*z*sum(orbit(quad) for quad in itertools.combinations(points,4)))

    def subsets(s):
        return itertools.chain.from_iterable(itertools.combinations(s,i) for i in range(len(s)+1))

    @lru_cache(None)
    def centered(points):
        return sum((-q)**(len(points)-len(s))*raw(s) for s in subsets(points))/sigma**len(points)

    @lru_cache(None)
    def repeated(seq):
        counts = {x:seq.count(x) for x in set(seq)}
        duplicated = next((x for x,n in counts.items() if n>=2),None)
        if duplicated is None:
            return centered(seq)
        r=list(seq)
        r.remove(duplicated)
        one=tuple(r)
        r.remove(duplicated)
        return repeated(tuple(r))+repeat*repeated(one)

    @lru_cache(None)
    def moment(kind, seq):
        if kind=='global':
            return repeated(seq)
        if kind=='positive':
            return repeated(seq)+(sigma/q)*repeated(tuple(sorted(seq+(root,))))
        if kind=='negative':
            return repeated(seq)-(sigma/(1-q))*repeated(tuple(sorted(seq+(root,))))
        if kind=='edge':
            return (2-3*q)*repeated(seq)-sigma*sum(
                repeated(tuple(sorted(seq+(u,)))) for u in (0,1,2))
        raise ValueError(kind)

    def gram(kind):
        V=tuple(i for i in vertices if kind in ('global','edge') or i!=root)
        pairs=list(itertools.combinations(V,2))
        if kind=='positive':
            pairs=[e for e in pairs if not progression(tuple(sorted(e+(root,))))]
        basis=[()]+[(i,) for i in V]+pairs
        M=np.array([[moment(kind,tuple(sorted(a+b))) for b in basis] for a in basis])
        eigenvalues=np.linalg.eigvalsh(M)
        # For the unquotiented edge localizer, X_i X_j gives three formal kernel vectors.
        positive=np.min(eigenvalues[eigenvalues>1e-8])
        assert eigenvalues[0]>-1e-8, (p,q,multiplier,kind,eigenvalues[0])
        print(p,format(q,'.6g'),multiplier,kind, len(basis),
              format(eigenvalues[0],'.9g'), sum(abs(eigenvalues)<1e-8),format(positive,'.9g'))

    for kind in ('global','positive','negative','edge'):
        gram(kind)


if __name__=='__main__':
    for prime in ([int(a) for a in sys.argv[1:]] or [11,17,23]):
        check(prime,.001,256)
