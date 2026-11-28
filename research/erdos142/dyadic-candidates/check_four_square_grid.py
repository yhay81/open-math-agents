"""Verify the whole fourth-grid upper bound with exact integer certificates."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json


def canonical(points, m):
    return min(tuple(sorted(((sx * x) % m, (sy * y) % m) for x,y in v))
               for a,b in points
               for swap in (False,True)
               for v in [[(y-b,x-a) if swap else (x-a,y-b) for x,y in points]]
               for sx,sy in product((-1,1), repeat=2))


def check(entry,m):
    cells={tuple(x) for x in entry['cells']}
    r=entry['subdivision']
    n=m*r
    mass=Counter()
    graph=defaultdict(set)
    for x,y,u,v,k in entry['rows']:
        assert type(k) is int and k>0 and (u%n or v%n)
        pts=[((x+i*u)%n,(y+i*v)%n) for i in range(4)]
        assert all((a//r,b//r) in cells for a,b in pts)
        for z,sign in zip(pts,(1,-1,-1,1)):
            mass[z]+=k*sign
            graph[z].update(pts)
    assert all(balance==0 for balance in mass.values())
    todo=set(graph)
    while todo:
        component={todo.pop()}
        stack=list(component)
        while stack:
            pending=graph[stack.pop()] & todo
            todo-=pending
            component|=pending
            stack.extend(pending)
        if len({(x//r,y//r) for x,y in component})<len(component):
            return
    raise AssertionError('certificate did not force a collision in a single open square')


def main():
    root=Path(__file__).resolve().parent
    m=4
    expected={canonical(c,m) for c in combinations(list(product(range(m),repeat=2)),5)}
    entries=json.loads((root/'four-square-certificates.json').read_text())
    assert len(expected)==len(entries)==53
    assert expected=={canonical([tuple(z) for z in d['cells']],m) for d in entries}
    for d in entries:
        check(d,m)
    print('4368 choices, 53 symmetry representatives, all certificates accepted')
    print('positive progression weights:',sum(len(d['rows']) for d in entries))


if __name__=='__main__':
    main()
