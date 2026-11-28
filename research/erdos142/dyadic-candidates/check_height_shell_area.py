"""Independently integrate angular capacity using truncated-power primitives."""
from fractions import Fraction as Q
import json
from pathlib import Path

profile = Path(__file__).with_name('bent24.json')
data = json.loads(profile.read_text())


def hinge_mean(a, b, k):
    if a == b:
        return max(0, a-k)
    return (max(0,b-k)**2 - max(0,a-k)**2) / (2*(b-a))


def arc_mean(a,b):
    return (a+b - Q(4,3)*hinge_mean(a,b,Q(1,16))
            - Q(5,8)*hinge_mean(a,b,Q(1,5))
            + Q(23,24)*hinge_mean(a,b,Q(5,23)))


heights = [Q(2*x, data['den']) for x in data['L']]
assert all(0<=x<=Q(1,4) for x in heights)
n = data['n']
g = [Q(x,data['den']) for x in data['G']]
e = Q(3,52)
low = 4*e/4 - e/n*sum(a+b for a,b in zip(g,g[1:]))
high = e/n*sum(arc_mean(a,b) for a,b in zip(heights,heights[1:]))
assert low+high == Q(1998175143623,30884355840000)
print('low area',low,'upper area',high,'total',low+high)
