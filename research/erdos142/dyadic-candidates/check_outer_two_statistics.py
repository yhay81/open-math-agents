"""Exact checks of the trajectory, rectangle and common central filling ranges."""
from fractions import Fraction as Q
from itertools import product


def check_trajectory():
    a, b = Q(1, 60), Q(1, 20)
    s, amplitude = 2*a/3, 8*a/3
    assert b*b == a/6-a*a
    four = [(Q(1,2)+s+k*a, Q(1,2)-s+k*a,
             Q(1,4)+k*b, Q(1,4)-k*b) for k in range(-2,3)]
    points = [four[k+2]+four[2-k]+(s if k%2 else Q(1,2)+s,)
              for k in range(-2,3)]
    for column in zip(*points):
        assert len({((y-x)%1) for x,y in zip(column,column[1:])}) == 1
        assert min(abs(x-Q(1,2)) for x in column) >= a/3
        assert min(column)>0 and max(column)<Q(2,3)
    for c in (0, Q(1,2), Q(9,11)):
        energy = [sum(((2*x)%1-c)**2 for x in row) for row in points]
        assert len(set(energy)) == 1
    f = [sum(max(0,x-Q(1,2)) for x in row) for row in points]
    assert f == [3*amplitude/4 + amplitude*(abs(k)==2) for k in range(-2,3)]
    assert sum((x-y)**2 for x,y in zip(points[2],points[0])) == amplitude


def check_placement():
    # All intervals are rounded outwards; these checks cover the whole parameter box.
    zeta=Q(1,10**6)
    qlo,qhi=Q('0.2499'),Q('0.25')
    llo,lhi=Q('0.7498'),Q('0.7501')
    sig=144*zeta+9*Q(1,10**6)
    assert sig < Q('0.000154')
    assert (1-sig)/4-Q(1,10**6)>qlo
    assert 3*(1-sig)/4>llo and Q(3,4)+Q(1,10**6)<lhi
    flo,fhi=Q(1,48)-Q(5,2)*zeta,Q(1,48)+zeta
    hmin,hmax=Q('.583'),Q('.584')
    assert Q(1,2)+flo/qhi>hmin and Q(1,2)+fhi/qlo<hmax
    for c,mu,lo,hi in [(0,Q(7,27),Q('.33'),Q('.35')),
                          (Q(1,2),Q(5,54),Q('.085'),Q('.088'))]:
        hiE=[(2*h-1-c)**2 for h in (hmin,hmax)]
        lower=(mu-zeta-sig-qhi*max(hiE))/lhi
        upper=(mu+zeta-qlo*min(hiE))/llo
        assert lo<lower<=upper<hi, (c, lower, upper)
        assert hi < (Q('0.99')-c)**2


def check_rectangles():
    for c,e_min,e_max in ((0,Q('.40'),Q('.41')), (Q(1,2),Q('.17'),Q('.18'))):
        for v,e in product((Q('.075'),Q('.085')),(e_min,e_max)):
            y=e-(2*v-c)**2
            assert 0 < y < (Q('.99')-c)**2

if __name__=='__main__':
    check_trajectory()
    check_placement()
    check_rectangles()
    print('All five exact torus terms, three energy centres, two filling ranges and all rectangle corners verified.')
