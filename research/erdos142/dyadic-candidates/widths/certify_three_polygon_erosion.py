"""Certify the three-sheet area identities for every 0 < epsilon < 10^-6.

Represent each intermediate value by its full polynomial in t=10^6 epsilon.
Every division must be exact polynomial division. Every order predicate must
have the same strict sign throughout the open unit interval.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering

import check_three_polygon_sum as geometry
from signed_sumset_exact import Q


ZERO = Q()
ONE = Q(Fraction(1))


@total_ordering
@dataclass(frozen=True)
class Polynomial:
    coeff: tuple

    def __init__(self, coefficients):
        coefficients = list(coefficients)
        while coefficients and coefficients[-1] == ZERO:
            coefficients.pop()
        object.__setattr__(self, 'coeff', tuple(coefficients))

    def __add__(self, other):
        other = as_polynomial(other)
        result = [ZERO] * max(len(self.coeff),len(other.coeff))
        for poly in (self,other):
            for index,value in enumerate(poly.coeff):
                result[index] += value
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial([-v for v in self.coeff])

    def __sub__(self, other):
        return self + -as_polynomial(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = as_polynomial(other)
        result = [ZERO] * max(0,len(self.coeff)+len(other.coeff)-1)
        for i,a in enumerate(self.coeff):
            for j,b in enumerate(other.coeff):
                result[i+j] += a*b
        return Polynomial(result)

    __rmul__ = __mul__

    def __truediv__(self,other):
        other = as_polynomial(other)
        assert other.coeff
        # A nonconstant denominator must also have no zero in the open interval.
        if len(other.coeff)>1:
            assert other < as_polynomial(0) or as_polynomial(0) < other
        remainder = list(self.coeff)
        result = [ZERO] * max(0,len(remainder)-len(other.coeff)+1)
        while len(remainder)>=len(other.coeff):
            shift = len(remainder)-len(other.coeff)
            factor = remainder[-1]/other.coeff[-1]
            result[shift] = factor
            for i,value in enumerate(other.coeff):
                remainder[shift+i] -= factor*value
            while remainder and remainder[-1]==ZERO:
                remainder.pop()
        assert not remainder, 'nonpolynomial coordinate encountered'
        return Polynomial(result)

    def __rtruediv__(self,other):
        return as_polynomial(other)/self

    def __lt__(self,other):
        coefficients = list((as_polynomial(other)-self).coeff)
        if not coefficients:
            return False
        assert len(coefficients)<=3, 'order predicate exceeds degree two'
        zero_value = coefficients[0]
        end_value = sum(coefficients,ZERO)
        middle_value = sum((a/2**i for i,a in enumerate(coefficients)),ZERO)
        assert middle_value!=ZERO, 'order changes or touches zero at midpoint'
        positive = ZERO<middle_value
        endpoints = [zero_value,end_value]
        if len(coefficients)==3:
            a,b,c = coefficients
            critical = -b/(2*c)
            if ZERO<critical<ONE:
                extremum = a+critical*(b+critical*c)
                assert extremum!=ZERO and (ZERO<extremum)==positive
        assert all(value==ZERO or (ZERO<value)==positive for value in endpoints)
        return positive


def as_polynomial(value):
    if isinstance(value, Polynomial):
        return value
    if not isinstance(value, Q):
        value = Q(Fraction(value))
    return Polynomial([value])


if __name__=='__main__':
    geometry.define_constants(as_polynomial(1),as_polynomial(Q(Fraction(0),Fraction(1))))
    sizes,count = geometry.check(Polynomial([ZERO,ONE/1000000]))
    print(f'Certified exact quadratic formulas for 0 < epsilon < 1/1000000. '
          f'Three sheet sizes {sizes}, clipped sum polygons {count}.')
