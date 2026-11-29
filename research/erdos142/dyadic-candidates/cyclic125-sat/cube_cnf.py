"""Generate an independent SAT instance for one cyclic 125-site occupancy profile.

Sites are numbered by their residue plus one, then the optional support variables
encode admissible assignments within each single residue class modulo five.
"""
from itertools import combinations, product
from pathlib import Path
import sys

def ap_edges(mod):
    return {tuple(sorted({(a+i*d)%mod for i in range(5)}))
            for a in range(mod) for d in range(1,mod)}

def make(counts, output, normalize=True, row_tables=True):
    assert len(counts)==25 and all(0<=n<=4 for n in counts)
    clauses=[tuple(-1-x for x in e) for e in sorted(ap_edges(125))]
    for x,n in enumerate(counts):
        cell=[1+x+25*i for i in range(5)]
        clauses.extend(tuple(-u for u in subset) for subset in combinations(cell,n+1))
        clauses.extend(combinations(cell,6-n))
    anchors=[]
    if normalize:
        for x,n in enumerate(counts):
            if n==4 and (not anchors or x%5!=anchors[0]%5):
                anchors.append(x)
                clauses.append((-1-x,))
                if len(anchors)==2: break
    highest=125
    if row_tables:
        edges=[sum(1<<u for u in e) for e in ap_edges(25)]
        for g in range(5):
            domain=[]
            for m in range(5):
                z=g+5*m
                domain.append([sum(1<<(m+5*h) for h in subset)
                               for subset in combinations(range(5),counts[z])
                               if not(z in anchors and 0 in subset)])
            selectors=[]
            for pattern in product(*domain):
                mask=sum(pattern)
                if any(mask&e==e for e in edges): continue
                highest+=1
                selectors.append(highest)
                for y in range(25):
                    atom=1+g+5*y
                    clauses.append((-highest,atom if mask>>y&1 else -atom))
            clauses.append(selectors)
    with Path(output).open('w') as f:
        f.write(f'p cnf {highest} {len(clauses)}\n')
        for c in clauses: f.write(' '.join(map(str,c))+' 0\n')
    return highest,len(clauses)

if __name__=='__main__':
    lines=Path(sys.argv[1]).read_text().splitlines()
    if sys.argv[2]=='control':
        counts=[(4 if z%5 and z//5 else 0) for z in range(25)]
    else:
        mask,*v=map(int,lines[int(sys.argv[2])].split())
        counts=[v[z%5]//5**(z//5)%5 for z in range(25)]
        assert sum(counts)==65 and sum((1<<z) for z,n in enumerate(counts) if n==4)==mask
    print(make(counts,sys.argv[3]))
