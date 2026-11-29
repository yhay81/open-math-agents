"""Verify balanced four-term rows and a strict derivative cycle by integer arithmetic."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict, deque
from zipfile import ZipFile
import sys,json

def canon(board,q):
    return min(tuple(sorted((sign*(x-a))%q for x in board)) for a in board for sign in (-1,1))

def verify(q,items):
    cap=5*q//9+1
    reps={canon(b,q) for b in combinations(range(q),cap)}
    seen=set()
    for obj in items:
        board=tuple(obj['board'])
        assert board in reps and board not in seen
        seen.add(board)
        r=obj['r']
        assert isinstance(r,int) and r>=2
        n=q*r
        sites={b*r+i for b in board for i in range(r)}
        root={x:x for x in sites}
        def find(x):
            while root[x]!=x:
                root[x]=root[root[x]]
                x=root[x]
            return x
        balance=defaultdict(int)
        for x,d,k in obj['steps']:
            assert 0<=x<n and 0<d<n and isinstance(k,int) and k>0
            row=[(x+i*d)%n for i in range(4)]
            assert set(row)<=sites
            for z,v in zip(row,(1,-1,-1,1)):
                balance[z]+=k*v
                root[find(z)]=find(x)
        assert not any(balance.values())
        edges={find(x):set() for x in sites}
        for x in sites:
            if x%r<r-1:
                edges[find(x)].add(find(x+1))
        degrees={v:0 for v in edges}
        for ns in edges.values():
            for v in ns:degrees[v]+=1
        ready=deque(v for v,d in degrees.items() if d==0)
        total=0
        while ready:
            u=ready.popleft()
            total+=1
            for v in edges[u]:
                degrees[v]-=1
                if degrees[v]==0:ready.append(v)
        assert total<len(edges),'derivative order has no cycle'
    assert seen==reps,(q,len(seen),len(reps))
    return len(seen)

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    if (here/'certificates.zip').exists():
        with ZipFile(here/'certificates.zip') as z:
            for name in sorted(z.namelist(),key=lambda s:int(s[4:-5])):
                q=int(name[4:-5])
                print(q,verify(q,json.loads(z.read(name))))
    else:
        for arg in sys.argv[1:]:
            q=int(arg)
            print(q,verify(q,json.loads((here/f'grid{q}.json').read_text())))
