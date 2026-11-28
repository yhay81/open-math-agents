"""Exact replay for the nonlinear five-term terminal block. Standard Python."""
from fractions import Fraction as F
from itertools import combinations, product
from math import log2

DEN=249568
# Lower g at v=0,1/6,...,4; all later entries vanish.
G=[23755,17898,14105,10936,8079,5222,2437,0]+[0]*17
# Upper L at u=-1/3,-1/6,0,1/6,...,1.
L=[31196,31196,23755,17562,13865,10792,7799,5222,2437]


def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def vertices(n):
    # Coordinates are sixths of physical normalized heights. The fourth
    # and fifth forms are even endpoints a=3x+z-3y, d=x+3z-3y.
    forms=[(1,0,0),(0,1,0),(0,0,1),(3,1,-3),(1,3,-3),(1,-1,0)]
    limits=[range(-n//3,n+1),range(-n//3,n+1),range(4*n//3+1),range(4*n+1),range(4*n+1),[0]]
    all_vertices=set()
    for ids in combinations(range(6),3):
        mat=[forms[i] for i in ids]
        cols=list(zip(*mat))
        denominator=det(*cols)
        if not denominator:
            continue
        assert 24%abs(denominator)==0
        for levels in product(*(limits[i] for i in ids)):
            x,z,y=(det(*[levels if k==j else cols[k] for k in range(3)])
                   *(24//denominator) for j in range(3))
            a,d=3*x+z-3*y,x+3*z-3*y
            if -8*n<=z<=x<=24*n and 0<=y<=32*n and 0<=a<=96*n and 0<=d<=96*n:
                all_vertices.add((x,z,y,a,d))
    return all_vertices


def val(values,p):
    # Return (24*DEN) times the linearly interpolated physical width.
    i,j=divmod(p,24)
    return (24-j)*values[i]+j*values[min(i+1,len(values)-1)]


def log_nat_bounds(x,n=60):
    # log(x) = 2*atanh((x-1)/(x+1)), for positive x >= 1.
    t=(x-1)/(x+1)
    assert 0<=t<1
    approx=2*sum((t**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    error=2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return approx,approx+error


def check(n=6,den=DEN,cutoff=2,g=G,angular=L):
    assert len(g)==4*n+1 and len(angular)==4*n//3+1 and all(0<=8*v<=den for v in g)
    assert all(0<8*v<=den for v in angular) and all(10*v<=den for v in angular[cutoff:])
    points=vertices(n)
    max1=max2=None
    for x,z,y,a,d in points:
        lx,lz=val(angular,x+8*n),val(angular,z+8*n)
        ga,gd,gy=val(g,a),val(g,d),val(g,y)
        e1=3*lx+lz-ga-3*gy
        e2=2*lx+2*lz-ga-gd-6*den
        max1=e1 if max1 is None else max(max1,e1)
        max2=e2 if max2 is None else max(max2,e2)
    assert max1<=0 and max2<=0
    lower_loss=sum(F(a+b,n*den) for a,b in zip(g,g[1:]))
    top_width=lambda x:min(4*x,4*x/3+F(1,12))
    upper_gain=F(0)
    for i,(a,b) in enumerate(zip(angular,angular[1:])):
        l,r=F(a,den),F(b,den)
        if i<cutoff: upper_gain+=(2*l+2*r)/(2*n)
        else:
            p=F(1,32)
            if (l-p)*(r-p)<0:
                t=(p-l)/(r-l)
                upper_gain+=(t*(top_width(l)+top_width(p))+(1-t)*(top_width(p)+top_width(r)))/(2*n)
            else:
                upper_gain+=(top_width(l)+top_width(r))/(2*n)
    J=upper_gain-lower_loss-F(1,12)
    area=F(1,16)+F(3,52)*J
    # Binary leading coefficient A=3(2*log2(3/2)*log2(1/P))^(1/3).
    # Use log(1/P)=4log2 + log(1/(16P)), where 16P>1.
    lo2,hi2=log_nat_bounds(F(2))
    _,hi3over2=log_nat_bounds(F(3,2))
    lo16P,_=log_nat_bounds(16*area)
    cube_upper=54*hi3over2*(4*hi2-lo16P)/(lo2**2)
    assert cube_upper<F(49984,10000)**3
    print('Exact vertices, worst residuals:',len(points),max1,max2)
    print('Exact J, P:',J,area)
    print('Decimal P, A:',float(area),3*(2*log2(1.5)*log2(1/area))**(1/3))
    return area


if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        check()
    else:
        import json
        from pathlib import Path
        data=json.loads(Path(sys.argv[1]).read_text())
        check(data['n'],data['den'],data['cutoff'],data['G'],data['L'])
