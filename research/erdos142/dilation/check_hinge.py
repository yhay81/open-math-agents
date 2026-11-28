"""Check the rational grids and coefficients in the 13/8 gain."""
from fractions import Fraction as Q
from math import lcm
from cert import extract, validate

all_sites = {Q(8), Q(13)}
def oscillation(a, b, k, j):
    center = a / 2
    radius = b - 3*a/2
    assert radius > 0
    left = [center-radius+radius/2**v for v in range(k, -1, -1)]
    right = [center+radius-radius/2**v for v in range(j+1)]
    assert left[-1] == center == right[0]
    for path in [left, right]:
        for x, x_new in zip(path, path[1:]):
            other = a-x
            assert x < x_new and other >= 0
            assert x + other == a
            assert x_new + other + max(x_new, other) <= b
            all_sites.update([x, x_new, other])
    all_sites.update([a, b, center])
    return left[0], right[-1]

a, b = oscillation(Q(8), Q(13), 7, 6)
L, U = oscillation(a, b, 3, 3)
assert (a, b) == (Q(385,128), Q(319,64))
assert (L, U) == (Q(2233,2048), Q(3927,2048))
assert 7*L/4 <= U
cert = extract('seven48.txt')
assert validate(cert) == {48:-Q(28,27), 84:Q(1)}
for kind, weight, lhs, rhs in cert:
    all_sites.update(L*i/48 for i in lhs+rhs)
B = lcm(*[(x/8).denominator for x in all_sites])
assert B == 786432
denominator = 4*(6*13*27 + Q(7,2) + 3*13)
assert denominator == 8594
print(f'{len(cert)} terminal certificate rows, all transfer steps verified')
print(f'8594 R(13 n/8) >= 8595 R(n) whenever {B} divides n')
