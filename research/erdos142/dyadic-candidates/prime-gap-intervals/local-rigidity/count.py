from itertools import product, permutations, combinations_with_replacement
from math import comb, factorial, lcm, prod


def patterns(m):
    modulus = lcm(*range(1, m + 1))
    powers = []
    factors = modulus
    for p in range(2, m + 1):
        if factors % p:
            continue
        q = 1
        while factors % p == 0:
            factors //= p
            q *= p
        compatible = []
        for order in permutations(range(q)):
            div = p
            while div < q and all(order[x] % div == order[x % div] % div for x in range(q)):
                div *= p
            if div == q:
                compatible.append(order)
        assert len(compatible) == factorial(p) ** ((q-1)//(p-1))
        lift = (modulus//q) * pow(modulus//q, -1, q)
        powers.append((q, lift, compatible))
    for choices in product(*(s[2] for s in powers)):
        yield tuple(sum(table[i%q] * lift for table,(q,lift,_) in zip(choices,powers)) % modulus
                    for i in range(m))


def formula(n,m,tables):
    modulus=lcm(*range(1,m+1))
    count=0
    for row in tables:
        offsets=[(x-i*n)%modulus for i,x in enumerate(row)]
        ascents=sum(a<b for a,b in zip(offsets,offsets[1:]))
        high=(n-1-offsets[0])//modulus
        count+=comb(high-ascents+m,m)
    return count


def direct(n,m):
    edges=[sum(1<<(a+j*d) for j in range(n)) for d in range(1,1+(n*m-1)//(n-1))
           for a in range(n*m-(n-1)*d)]
    count=0
    # A larger adjacent gap is already an explicit missed progression of step one.
    for offsets in combinations_with_replacement(range(n),m):
        holes=sum(1<<(i*n+u) for i,u in enumerate(reversed(offsets)))
        count+=all(holes & edge for edge in edges)
    return count


if __name__ == '__main__':
    cases=0
    for m,maximum in [(1,15),(2,20),(3,23),(4,17),(5,12),(6,10)]:
        tables=list(patterns(m))
        for n in range(m+1,maximum+1):
            answer=formula(n,m,tables)
            assert answer==direct(n,m),(n,m,answer,direct(n,m))
            cases+=1
        print('M',m,'residue patterns',len(tables),'last n',maximum,'count',answer)
    print('exact comparisons',cases)
