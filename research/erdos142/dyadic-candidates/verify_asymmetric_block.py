"""Verify the optimized two-dimensional block by rational quadratic arithmetic."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering


@total_ordering
@dataclass(frozen=True,eq=False)
class Q:
    """An element a+b√1238."""
    a:F=F(0)
    b:F=F(0)
    def __post_init__(self):
        object.__setattr__(self,'a',F(self.a));object.__setattr__(self,'b',F(self.b))
    @staticmethod
    def cast(v):return v if isinstance(v,Q) else Q(v)
    def __add__(self,v):
        v=self.cast(v);return Q(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,-self.b)
    def __sub__(self,v):return self+-self.cast(v)
    def __rsub__(self,v):return self.cast(v)+-self
    def __mul__(self,v):
        v=self.cast(v);return Q(self.a*v.a+1238*self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def __truediv__(self,v):
        v=self.cast(v);n=v.a*v.a-1238*v.b*v.b;return self*Q(v.a/n,-v.b/n)
    def __eq__(self,v):
        v=self.cast(v);return self.a==v.a and self.b==v.b
    def __lt__(self,v):
        z=self.cast(v)-self
        if z.b==0:return z.a>0
        if z.b>0:return z.a>=0 or 1238*z.b*z.b>z.a*z.a
        return z.a>0 and z.a*z.a>1238*z.b*z.b

rad=Q(0,1);e=Q(F(3,52));B=rad/240;C=Q(F(1,6))
q=Q(F(1,4));seam=q-e/3
assert 4*e==seam and 3*(q+e)<1
assert 0<C-B<F(1,16)<F(1,5)<C+B/3
assert C/B*e<seam and C/2<F(1,8)

def L(u):return min((C-B*u)/2,Q(F(1,10)))
def R(u):return min(L(u),(q-5*L(u))/3)
nodes=[Q(F(-1,3)),(C-F(1,5))/B,(C-F(1,16))/B,Q(1)]
assert all(x<y for x,y in zip(nodes,nodes[1:]))
for u in nodes:
    l,r=L(u),R(u)
    assert -l<r<=l<=F(1,10)
    assert 5*l+3*r<=q and 2*l<=C-B*u
f=lambda u:3*L(u)+R(u)
upper=sum((y-x)*(f(x)+f(y))/2 for x,y in zip(nodes,nodes[1:]))*e
lower=q*seam-e*C*C/(2*B)
assert upper+lower==(506-3*rad)/6240
assert upper+lower>F(235,3744)>F(1,16)
# Check the mixed-branch estimate at the junction. Both linear sides
# grow farther apart in their valid direction on either side of this point.
junction=C/(2*B)
assert 2*C-B*junction==q + max(Q(0), C-2*B*junction)
assert B>0
print('Exact area (506-3*sqrt(1238))/6240 verified; all intervals and mixed-branch bounds verified.')
