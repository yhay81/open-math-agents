"""Rule out eleven grid sites in a curvature mask having at most three arcs."""
from itertools import combinations
from math import gcd

m=18
# In each translated or unit-dilated copy, all the derivatives agree.
patterns=((0,9),(0,6,12),(0,2,4,6,8,10))
equal_sets={frozenset((b+a*x)%m for x in row) for row in patterns
            for b in range(m) for a in range(m) if gcd(a,m)==1}

def triples(total,positive):
    first=1 if positive else 0
    for a in range(first,total+1):
        for b in range(first,total-a+1):
            c=total-a-b
            if c>=first:yield a,b,c

def possible(lengths,gaps):
    cursor=0; runs=[]
    for length,gap in zip(lengths,gaps):
        runs.append(range(cursor,cursor+length))
        cursor+=length+gap
    assert cursor==m
    sites=set().union(*runs)
    eq={x:{x} for x in sites}
    for S in equal_sets:
        if S<=sites:
            cls=set.union(*(eq[x] for x in S))
            for x in cls:eq[x]=cls
    # Strict inequalities increase along each oriented interval.
    nodes={min(eq[x]) for x in sites}
    arcs={(min(eq[x]),min(eq[x+1])) for r in runs for x in r if x+1 in r}
    # Acyclicity is equivalent to the existence of real derivative values.
    while nodes:
        heads={y for x,y in arcs}
        minimal=nodes-heads
        if not minimal:return False
        arcs={(x,y) for x,y in arcs if x not in minimal}
        nodes-=minimal
    return True

assert len(equal_sets)==69
for n in [10,11]:
    passed=total=0
    for lengths in triples(n,True):
        for gaps in triples(m-n,False):
            total+=1;passed+=possible(lengths,gaps)
    print(n,total,passed)
    if n==11:assert (total,passed)==(1620,0)
    else:assert passed>0
