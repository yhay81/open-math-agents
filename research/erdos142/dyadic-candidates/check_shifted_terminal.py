"""Exact ONE-cut terminal certificate. Usage: python3 check_shifted_terminal.py [bent24.json]"""
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from math import log2

E = F(37, 500)
CUT = -F(11, 100)
SHIFT = 1 / (4 * E)
SEAM = SHIFT + CUT
PROFILE_AREA = F(1998175143623, 30884355840000)
EXPECTED = F(4916247029788543, 75244500000000000)
COLUMNS = ((-1, 0), (3, -1), (-3, 3), (1, -3), (0, 1))
POSITIVE = ((0, 1), (1, 3), (1, 1), (3, 1), (1, 0))
NORMALS = POSITIVE + tuple((-a, -b) for a,b in POSITIVE)
PROJECTIONS = tuple(tuple(a*u+b*v for u,v in COLUMNS) for a,b in NORMALS)


def interp(vals, index):
    i, t = divmod(index, 1)
    i = int(i)
    assert 0 <= i < len(vals)
    return vals[i] + t*(vals[min(i+1, len(vals)-1)]-vals[i])


def capacity(l):
    w=2*l
    if w<=F(1,16): return 2*w
    if w<=F(1,5): return 2*w/3+F(1,12)
    if w<=F(5,23): return (5+w)/24
    return w


def segment_integral(l,r):
    phases=[F(0), F(1)]
    for k in (F(1,32), F(1,10), F(5,46)):
        if min(l,r)<k<max(l,r): phases.append((k-l)/(r-l))
    phases.sort()
    return sum((b-a)*(capacity(l+(r-l)*a)+capacity(l+(r-l)*b))/2
               for a,b in zip(phases,phases[1:]))


def ceil(x):
    return -int(-x//1)


def possible_angle_word(intervals):
    # D of the open angle box has upper support cap in each tested normal.
    cap=[sum(t*(hi if t>0 else lo) for t,(lo,hi) in zip(proj,intervals))
         for proj in PROJECTIONS]
    for u in range(1-ceil(cap[9]), ceil(cap[4])):
        for v in range(1-ceil(cap[5]), ceil(cap[0])):
            if all(a*u+b*v<k for (a,b),k in zip(NORMALS,cap)): return True
    return False


def replay(data):
    assert data['n']==24 and data['den']==100000
    g, rad=([F(v,data['den']) for v in data[name]] for name in ('G','L'))
    assert len(g)==97 and len(rad)==33
    assert all(all(0<=v<=u<=F(1,8) for u,v in zip(row,row[1:])) for row in (g,rad))
    assert g[48]==0 and SEAM>2 and 1<=SEAM<=4
    gain=sum(segment_integral(l,r) for l,r in zip(rad,rad[1:]))/24
    loss=sum(u+v for u,v in zip(g,g[1:]))/24
    J=gain-loss-F(1,12)
    assert F(1,16)+F(3,52)*J==PROFILE_AREA
    removed=0
    for j,(l,r) in enumerate(zip(rad,rad[1:])):
        fraction=max(0,min(1,24*(CUT+F(1,3))-j))
        removed+=fraction*segment_integral(l,l+fraction*(r-l))/24
    area=F(1,16)+E*(J+(CUT+F(1,3))/4-removed)
    assert area==EXPECTED and area>F(172393981161,2662400000000)

    @lru_cache(None)
    def lower(hi):
        radius=F(1,8)-interp(g,24*hi)
        return -radius,radius

    @lru_cache(None)
    def upper(lo,hi):
        small=interp(rad,24*(hi+F(1,3)))
        large=interp(rad,24*(lo+F(1,3)))
        arcs=[(-F(1,8)-large,-F(1,8)+large)]
        limit=min(large,F(5,46))
        if small< F(5,46):
            left=[]; right=[]
            for l in (small,limit,F(1,32),F(1,10)):
                if not small<=l<=limit: continue
                d=max(0,(10*l-1)/8)
                w=min(2*l,(F(1,4)-2*l)/3,(5-46*l)/24)
                left.append(F(1,8)-l+d)
                right.append(F(1,8)-l+d+w)
            arcs.append((min(left),max(right)))
        return arcs

    def angle(lo,hi,allow_low=True,allow_high=True):
        arcs=[]
        if allow_low and lo<=SEAM: arcs.append(lower(min(hi,SEAM)))
        if allow_high and hi>=SEAM: arcs.extend(upper(max(lo,SEAM)-SHIFT,hi-SHIFT))
        return arcs

    gap=4-SEAM
    end_case=((1-gap/3,F(1)),(1-gap,F(1)),(F(0),gap/3))
    odd_case=((-3*CUT,F(1)),(-F(1,3),CUT),(F(0),F(1,3)+CUT))
    todo=[(end_case,True,0),(odd_case,False,0)]
    visited=0
    while todo:
        box,high_end,depth=todo.pop()
        visited+=1
        (xl,xh),(zl,zh),(yl,yh)=box
        if xh<zl: continue
        al,ah=max(SEAM if high_end else 0,3*xl+zl-3*yh),min(4,3*xh+zh-3*yl)
        dl,dh=max(0,xl+3*zl-3*yh),min(4,xh+3*zh-3*yl)
        if al>ah or dl>dh: continue
        cells=[angle(al,ah,allow_low=not high_end),angle(xl+SHIFT,xh+SHIFT),
               (lower(yh),),angle(zl+SHIFT,zh+SHIFT,allow_high=high_end),angle(dl,dh)]
        if not any(possible_angle_word(word) for word in product(*cells)): continue
        assert depth<30,(high_end,box)
        i=max(range(3),key=lambda i:(3 if i==2 else 1)*(box[i][1]-box[i][0]))
        lo,hi=box[i]; mid=(lo+hi)/2
        for part in ((lo,mid),(mid,hi)):
            todo.append((box[:i]+(part,)+box[i+1:],high_end,depth+1))
    return visited,area


if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('bent24.json')
    count,p=replay(json.loads(path.read_text()))
    print('boxes',count,'exact area',p)
    print('binary coefficient',3*(2*log2(1.5)*log2(1/p))**(1/3))
