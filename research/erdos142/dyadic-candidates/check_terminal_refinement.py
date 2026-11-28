"""Check the mass and quartic height inequality using rational arithmetic."""

import json
from fractions import Fraction as F
from pathlib import Path
from math import log2

from check_bent_terminal import log_nat_bounds


def capacity(w):
    if w <= F(1, 16):
        return 2 * w
    if w <= F(1, 5):
        return 2 * w / 3 + F(1, 12)
    if w <= F(5, 23):
        return (5 + w) / 24
    return w


def integral_segment(a, b):
    knots = [F(0), F(1)]
    for value in (F(1, 16), F(1, 5), F(5, 23)):
        if min(a, b) < value < max(a, b):
            knots.append((value - a) / (b - a))
    knots.sort()
    return sum((r - l) * (capacity(a + (b-a)*l) + capacity(a + (b-a)*r)) / 2
               for l, r in zip(knots, knots[1:]))


def area(data):
    n = data['n']
    radius = [F(x, data['den']) for x in data['L']]
    loss = sum(F(a+b, n * data['den']) for a, b in zip(data['G'], data['G'][1:]))
    top = sum(integral_segment(2*a, 2*b) for a, b in zip(radius, radius[1:])) / n
    return F(1, 16) + F(3, 52) * (top - loss - F(1, 12))


def main():
    data = json.loads(Path(__file__).with_name('bent24.json').read_text())
    p = area(data)
    assert p == F(1998175143623, 30884355840000)
    assert p > F(5744171, 88800000)
    lower2, upper2 = log_nat_bounds(F(2))
    _, upper3over2 = log_nat_bounds(F(3, 2))
    lower16p, _ = log_nat_bounds(16*p)
    cube_upper = 54*upper3over2*(4*upper2-lower16p)/lower2**2
    assert cube_upper < F(4997016, 1000000)**3
    # For |p(t)|<=1, Young absorbs 144 lambda |p(t)| v² |p''|
    # into 12 lambda v⁴+432 lambda p(t)²(p'')².
    lam = F(1,100)
    assert 144**2 == 4*12*432
    assert 6 - 396*lam >= 1
    print('Exact area:', p)
    print('Binary leading coefficient:',3*(2*log2(1.5)*log2(1/p))**(1/3))
    print('Fourth derivative coefficients verified.')


if __name__ == '__main__':
    main()
