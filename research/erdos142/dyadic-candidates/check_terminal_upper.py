"""Check a global bound for the measurable g,L model by integer arithmetic."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path
from math import log2


def verify_one(data,verbose=True):
    n,scale=data['n'],data['scale']
    assert type(n) is int and n>0 and n%3==0 and type(scale) is int and scale>0
    lo,hi=-n//3,n
    # Unscaled objective sum S_i - 2 sum g_j. Subtract weighted inequalities.
    g=[-2*scale]*(4*n)
    l=[0]*(hi-lo)
    mixed=0
    for word in data['dual']:
        assert len(word)==5 and all(type(c) is int for c in word)
        typ,x,z,y,weight=word
        a=3*x+z-3*y; d=x+3*z-3*y
        assert typ in (0,1) and weight>=0
        assert lo<=z<=x<hi and 0<=y<4*n//3 and 0<=a<4*n and 0<=d<4*n
        if typ==0:
            l[x-lo]-=3*weight
            l[z-lo]-=weight
            g[y]+=3*weight
            g[a]+=weight
        else:
            l[x-lo]-=2*weight
            l[z-lo]-=2*weight
            g[a]+=weight
            g[d]+=weight
            mixed+=weight
    # S<=F(L)=min(4L,4L/3+1/12). For signed coefficient l_i, the max of
    # S+(l_i/scale)L is achieved at (L,S)=(0,0),(1/32,1/8),(1/8,1/4).
    band=data.get('band',[0,hi-lo])
    assert len(band)==2 and all(type(c) is int for c in band) and 0<=band[0]<=band[1]<=hi-lo
    numerator480=120*mixed+60*sum(max(0,v) for v in g)
    for i,v in enumerate(l):
        if i<band[0]:
            numerator480+=max(0,120*scale+60*v)
        elif i>=band[1]:
            # L=1/10 gives total width 13/60.
            numerator480+=max(0,60*scale+15*v,104*scale+48*v)
        else:
            numerator480+=max(0,60*scale+15*v,120*scale+60*v)
    J=F(numerator480,480*n*scale)-F(1,12)
    upper=F(1,16)+F(3,52)*J
    lower=F(5744171,88800000)
    exponent=3*(2*log2(1.5)*log2(1/upper))**(1/3)
    if verbose:
        print(n,band,len(data['dual']),'rows, upper area',upper,float(upper),
              'gap',float(upper-lower),'coefficient floor',exponent)
    return upper


def verify(path):
    data=json.loads(path.read_text())
    if data.get('kind')!='threshold-cover':
        return verify_one(data)
    reached=F(0)
    upper=F(0)
    for item in data['certificates']:
        left,right=(F(t,item['n']) for t in item['band'])
        assert left<=reached<=right
        reached=right
        upper=max(upper,verify_one(item,False))
    assert reached==F(4,3)
    print(len(data['certificates']),'bands cover all cutoffs; upper area',upper,float(upper),
          'gap',float(upper-F(5744171,88800000)),'coefficient floor',3*(2*log2(1.5)*log2(1/upper))**(1/3))
    return upper


if __name__=='__main__':
    for name in sys.argv[1:]:verify(Path(name))
