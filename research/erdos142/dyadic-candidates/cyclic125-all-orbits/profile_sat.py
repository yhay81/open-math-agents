"""A compact 125-site SAT encoding with occupancy variables and local geometric cuts."""
import itertools
from pathlib import Path
def ap_edges(mod):
    return {tuple(sorted((a+i*d)%mod for i in range(5)))
            for a in range(mod) for d in range(1,mod)}


class Geometry:
    def __init__(self,table):
        codes=[tuple(map(int,line.split())) for line in Path(table).read_text().splitlines()]
        assert len(codes)==3125
        self.profiles=[tuple(n//5**i%5 for i in range(5)) for n in range(3125)]
        self.row=[self.profiles[n] for n,cyc,plane in codes if cyc]
        planes={self.profiles[n] for n,cyc,plane in codes if plane}
        # The complement of a hereditary profile family is the upset generated
        # by the forbidden vectors minimal in the product order.
        def lower(v,i):
            return v[:i]+(v[i]-1,)+v[i+1:]
        self.minimal=[v for v in self.profiles if v not in planes and
                      all(not v[i] or lower(v,i) in planes for i in range(5))]
        self.base=sorted({tuple(sorted(points,key=lambda z:z%5)) for points in ap_edges(25)
                          if len({z%5 for z in points})==5})
        assert len(self.base)==250
        self.edges=[tuple(-z-1 for z in edge) for edge in sorted(ap_edges(125))]

class Formula:
    def __init__(self,geometry,h,f,cap,target=65):
        self.clauses=list(geometry.edges)
        self.variables=225
        # y[z,t] is true when at least t of the five sites above z are selected
        def y(z,t):
            return 126+4*z+(t-1)
        lower=[4 if h>>z&1 else 0 for z in range(25)]
        upper=[4 if h>>z&1 else 3 if f>>z&1 else 0 for z in range(25)]
        anchors=[]
        for z in range(25):
            sites=tuple(z+25*i+1 for i in range(5))
            for t in range(1,5):
                atom=y(z,t)
                if t<=lower[z]:self.clauses.append((atom,))
                if t>upper[z]:self.clauses.append((-atom,))
                for pick in itertools.combinations(sites,t):
                    self.clauses.append((atom,)+tuple(-v for v in pick))
                for missing in itertools.combinations(sites,6-t):
                    self.clauses.append((-atom,)+missing)
            if h>>z&1 and len(anchors)<2 and (not anchors or z%5!=anchors[0]%5):
                anchors.append(z);self.clauses.append((-1-z,))
        slack=sum(cap)-target
        assert slack>=0
        deficits=[[self.var() for _ in range(slack)] for _ in range(5)]
        for g in range(5):
            cells=list(range(g,25,5))
            choices=[]
            for v in geometry.row:
                d=cap[g]-sum(v)
                if 0<=d<=slack and all(lower[z]<=n<=upper[z] for z,n in zip(cells,v)):
                    sel=self.var();choices.append(sel)
                    for z,n in zip(cells,v):
                        if n>lower[z]:self.clauses.append((-sel,y(z,n)))
                        if n<upper[z]:self.clauses.append((-sel,-y(z,n+1)))
                    for loss in deficits[g][:d]:self.clauses.append((-sel,loss))
            self.clauses.append(choices)
        # Forbid a total row deficit of slack+1 or more.
        def split(total,parts):
            if parts==1:
                if total<=slack:yield (total,)
                return
            for x in range(min(slack,total)+1):
                for b in split(total-x,parts-1):yield (x,)+b
        for d in split(slack+1,5):
            self.clauses.append(tuple(-deficits[g][n-1] for g,n in enumerate(d) if n))
        for e in geometry.base:
            for v in geometry.minimal:
                if all(n<=upper[z] for z,n in zip(e,v)):
                    self.clauses.append(tuple(-y(z,n) for z,n in zip(e,v) if n>lower[z]))

    def var(self):
        self.variables+=1
        return self.variables
    def write(self,dest):
        with Path(dest).open('w') as f:
            f.write(f'p cnf {self.variables} {len(self.clauses)}\n')
            for c in self.clauses:f.write(' '.join(map(str,c))+' 0\n')
