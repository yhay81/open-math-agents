"""Exact feasibility of four-term branch words for the two-arc mask."""
from fractions import Fraction as F
from itertools import product

intervals = [(F(0), F(2, 9)), (F(4, 9), F(7, 9))]
for e in product(range(2), repeat=4):
    for mid in product(range(2), range(2), range(3)):
        wrap = (0,) + mid
        intervals_i = [(lo+w, hi+w) for j, w in zip(e, wrap)
                       for lo, hi in (intervals[j],)]
        lower, upper = F(0), F(1, 2)
        for j in range(4):
            for k in range(j+1, 4):
                lower = max(lower,(intervals_i[k][0]-intervals_i[j][1])/(k-j))
                upper = min(upper,(intervals_i[k][1]-intervals_i[j][0])/(k-j))
        if lower < upper:
            print(''.join(map(str,e)), ''.join(map(str,wrap)),lower,upper)
