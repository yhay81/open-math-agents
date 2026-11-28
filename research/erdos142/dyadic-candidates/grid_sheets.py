"""Seek an integer sheet choice for a full nine-cell 3D cap with even rectification."""
from fractions import Fraction as F
from itertools import permutations,product
from pathlib import Path
import json
from grid_caps import caps,line_patterns
d=3;q=3
xyz=list(product(range(3),repeat=3))
index={a:i for i,a in enumerate(xyz)}
maps=[]
for shift in xyz:
    for p in permutations(range(d)):
        for signs in product([1,-1],repeat=d):
            maps.append([1<<index[tuple((signs[k]*v[p[k]]+shift[k])%3 for k in range(d))] for v in xyz])
def maskpts(c):return [i for i in range(27) if c>>i&1]
def orbit(c):
    pts=maskpts(c)
    return {sum(f[i] for i in pts) for f in maps}
pats=set(line_patterns(3))
def check(cap):
    pts=[xyz[i] for i in maskpts(cap)]
    # An admissible label triple determines each integer even defect uniquely:
    # its difference from the digit defect divided by 3 is strictly <2/3;
    # when distance is exactly 2/3 that alternative cannot occur.
    rows={}
    for seq in product(range(9),repeat=5):
        if not all(tuple(pts[i][k] for i in seq) in pats for k in range(3)):continue
        a,b,c=seq[0],seq[2],seq[4]
        row=[0]*9;row[a]+=1;row[b]-=2;row[c]+=1
        delta=[pts[a][k]-2*pts[b][k]+pts[c][k] for k in range(3)]
        v=[-((x+1)//3) for x in delta]
        key=tuple(row)
        if key in rows:assert rows[key]==v
        rows[key]=v
    system=[[F(x) for x in list(k)+v] for k,v in rows.items()]
    n=len(system);i=0
    for j in range(9):
        sel=next((a for a in range(i,n) if system[a][j]),None)
        if sel is None:continue
        system[i],system[sel]=system[sel],system[i]; lead=system[i][j]
        system[i]=[x/lead for x in system[i]]
        for a in range(n):
            if a!=i and system[a][j]:
                coeff=system[a][j]
                system[a]=[x-coeff*y for x,y in zip(system[a],system[i])]
        i+=1
    bad=any(not any(x[:9]) and any(x[9:]) for x in system)
    return len(rows),i,bad
def main():
    allcaps=set(caps(9,3)); results=[]
    while allcaps:
        c=min(allcaps);o=orbit(c);assert o<=allcaps
        allcaps-=o
        rows,rank,bad=check(c)
        print('orbit',len(o),'cap',c,'eq',rows,'rank',rank,'inconsistent',bad,flush=True)
        results.append({'cap':c,'orbit_size':len(o),'rows':rows,'rank':rank,'inconsistent_over_reals':bad})
    (Path(__file__).parent/'grid-sheets-result.json').write_text(json.dumps(results))
if __name__=='__main__':main()
