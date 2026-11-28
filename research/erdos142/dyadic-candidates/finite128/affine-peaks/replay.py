"""Check a single explicit affine upper bound at every interval length n >= 2^30."""
from fractions import Fraction
import importlib.util
from pathlib import Path

root=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('certified_peaks',root/'peaks/replay.py')
pk=importlib.util.module_from_spec(spec)
spec.loader.exec_module(pk)
ceil=pk.ceil_div
m,d,a=115,18451,10644
n0=1<<30
width=2*m*d
allowed={(5,4),(115,67),(120,70),(124,73),(127,75),(128,75)}
seed=pk.base_proof.load_proof(pk.stage/'finite.proof',10000,allowed)
cap=pk.extend_caps(seed,(m-1)*d)
U=cap[:d+2]
L=d+1
r=U[m]
b=pk.base_proof.Boundary(U)
rhs,g=b.fraction(n0,m,d,a)
P=rhs-b.fraction(n0-1,m,d,a)[0]
rhs-=2*pk.previous.edge_slices(n0,m,d,a,cap)
Q=rhs-P*n0
w=[U[L]-U[j] for j in range(1,L)]
B,C=pk.constants(r)
num,den=C.numerator,C.denominator
known=[0]+[int(line.split()[1]) for line in (root/'peak-prefix/short.txt').read_text().splitlines()]
known.extend([64]*3)
short=[min(U[v],known[v] if v<len(known) else 64+v-104) for v in range(m)]
chosen=[v for v in range(1,m) if short[v]<r]
A=2*len(chosen);E=2*sum(short[v] for v in chosen)
old=0
def largest(low,high,predicate):
    assert predicate(low) and not predicate(high)
    while high>low+1:
        mid=(low+high)//2
        if predicate(mid):low=mid
        else:high=mid
    return low
def edge_cost(c,previous):
    return (r-1)*sum(y*max(0,(2*m*j*P)//g-c+1+previous) for j,y in enumerate(w,1))
for j in range(6):
    c=largest(old,10000,lambda c:edge_cost(c,old)>=g*c)
    if c==old:break
    old=c
infinity=[ceil(t*m*P,g) for t in range(1,L)]
history=[]
for j in range(6):
    xmin=n0-(5-j)*width
    assert xmin-width>=(m-1)*d+8*width and xmin//d>=m
    def peak_cost(c):
        mass=m*(P*xmin+Q-g*c)
        total=0
        for t in range(1,L):
            assert mass>g*(t*E+r*(t-1))
            assert xmin+(m-2-A)*t+1>0
            k=max(ceil(t*mass,g*(xmin+m*t-1)),
                  ceil(t*(mass-g*t*E),g*(xmin+(m-A)*t-1)),
                  ceil(t*(mass-g*(t*E+r*(t-1))),g*(xmin+(m-2-A)*t+1)))
            k=min(k,infinity[t-1])
            phi=max(0,ceil(t*B*den-num*(r*t-k),den))
            total+=2*(L-t)*phi
        return total
    c=largest(old,200000,lambda c:edge_cost(c,old)+peak_cost(c)>=g*c)
    history.append(c)
    old=c
intercept=Q-g*old
print('D',d,'a',a,'B(r)',B,'support slope',C,'valid from n',n0)
print('uniform deductions',history)
print('upper = floor((',P,'* n +',intercept,') /',g,')')
print('slope',Fraction(P,g),'intercept',Fraction(intercept,g))
def exact_cost(n,s):
    result=g*s
    for j,wt in enumerate(w,1):
        inside=(P*(n-2*m*j)+Q)//g-history[-2]
        result+=(r-1)*wt*max(0,s-inside)
    for t in range(1,L):
        q,remainder=divmod(n,t)
        J=q+m-1+(remainder>0)
        # At most r times the number of longer lanes is added to
        # (q+m-1)K, before subtracting the end-window shortfall.
        k=max(ceil(m*s,J),ceil(m*s-t*E,J-A),
              ceil(m*s-r*remainder,q+m-1),
              ceil(m*s-t*E-r*remainder,q+m-1-A))
        result+=2*(L-t)*max(0,ceil(t*B*den-num*(r*t-k),den))
    return result

for j in (30,31,32,36,40,50):
    n=1<<j
    bound=(P*n+intercept)//g
    exact=bound
    while exact_cost(n,exact)>P*n+Q:
        exact-=1
    assert exact_cost(n,exact+1)>P*n+Q
    old=(n//n0)*619421368
    print('2^'+str(j),'affine',bound,'individual',exact,'difference from repeating the previous 2^30 bound',old-exact)
