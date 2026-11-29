"""Find a centered tripling system with branching, using only integer arithmetic."""
from itertools import combinations
from collections import Counter
def components(vertices,edge):
    seen=set()
    finish=[]
    def explore(v):
        if v in seen:return
        seen.add(v)
        for w in edge[v]:explore(w)
        finish.append(v)
    rev={v:[] for v in vertices}
    for v in vertices:
        explore(v)
        for w in edge[v]:rev[w].append(v)
    seen.clear()
    def back(v,part):
        if v not in seen:
            seen.add(v);part.append(v)
            for w in rev[v]:back(w,part)
    for v in reversed(finish):
        if v not in seen:
            part=[]
            back(v,part)
            yield part
def find(q,cells,p=2):
    n=q*p
    for a in range(n):
        v={i for i in range(n) if ((a+i)%n)//p in cells and ((a-i-1)%n)//p in cells}
        edge={i:[u for delta in range(3) if (u:=(3*i+delta)%n) in v] for i in v}
        for c in components(v,edge):
            if any(len(set(edge[i])&set(c))>=2 for i in c):return(a,c)
def orbits(q,cap):
    seen=set()
    for s in combinations(range(q),cap):
        if s in seen:continue
        yield set(s)
        for sign in (-1,1):
            for a in range(q):
                seen.add(tuple(sorted((a+sign*x)%q for x in s)))
if __name__=='__main__':
    counts=Counter()
    for board in orbits(18,11):
        for subdivision in (2,3):
            if find(18,board,subdivision):
                counts[subdivision]+=1
                break
        else:
            raise AssertionError(sorted(board))
    assert counts=={2:902,3:10}
    print('All 912 eleven-cell boards excluded:',dict(counts))
