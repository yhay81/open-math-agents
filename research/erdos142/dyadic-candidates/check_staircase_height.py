"""Exact area of a constant-on-intervals height profile, and robust angle/height checks."""
from fractions import Fraction as Q
import json
from pathlib import Path

import check_shifted_terminal as seam


DEN = 1000000
RHO = Q(1,DEN)


def ceil(x):
    return -((-x.numerator)//x.denominator)


def rounded_integral(x,y,lower):
    """Average rounded width along the line between two endpoint radii."""
    lo,hi=sorted((x*DEN,y*DEN))
    if lower:
        fn=lambda n: Q(1,4)-2*n*RHO
    else:
        fn=lambda n: seam.capacity(n*RHO)
    if lo==hi:
        return fn(int(lo) if lower else ceil(lo))
    first=int(lo)
    last=ceil(hi)
    pieces=[]
    for j in range(first,last):
        left=max(lo,j)
        right=min(hi,j+1)
        if right>left:
            pieces.append((right-left)*fn(j if lower else j+1))
    return sum(pieces)/(hi-lo)


def integral_on_grid(values,grid_start,begin,end,lower):
    total=Q(0)
    for i,(a,b) in enumerate(zip(values,values[1:])):
        origin=grid_start+Q(i,24)
        u=max(Q(0),24*(begin-origin))
        v=min(Q(1),24*(end-origin))
        if u<v:
            total+=(v-u)/24*rounded_integral(a+u*(b-a),a+v*(b-a),lower)
    return total


def replay():
    data=json.loads(Path(__file__).with_name('bent24.json').read_text())
    g,rad=([Q(i,data['den']) for i in data[key]] for key in ('G','L'))
    assert max(rad)+RHO<Q(1,8)
    # The exact regular guard residuals are -30 and -54 in the
    # 24*100000 normalization, as reproduced by check_bent_terminal.py bent24.json.
    assert 8*RHO < Q(30,24*data['den'])
    assert 6*RHO < Q(54,24*data['den'])
    # The largest endpoint slope as a function of L is 5/3.
    margin=Q(1,100000)
    assert 2*RHO < margin
    original=seam.possible_angle_word
    def enlarged(intervals):
        return original([(l-margin,r+margin) for l,r in intervals])
    seam.possible_angle_word=enlarged
    try:
        count,old_area=seam.replay(data)
    finally:
        seam.possible_angle_word=original
    total=seam.E*(integral_on_grid(g,Q(0),Q(0),seam.SEAM,True)
                   + integral_on_grid(rad,-Q(1,3),seam.CUT,Q(1),False))
    assert isinstance(total,Q) and total>old_area
    print('Robust exceptional boxes:', count, 'staircase area:',total, float(total))
    return total


if __name__=='__main__':
    from math import log2
    p=replay()
    print('Binary exponent coefficient:',3*(2*log2(1.5)*log2(1/p))**(1/3))
