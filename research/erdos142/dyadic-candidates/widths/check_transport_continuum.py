"""Independent exact test of the six-width rational interval transports.

Test all formal marginal jumps by bounded-degree interpolation. Certify signs
on real intervals by the triangle inequality for a centered Taylor series.
"""
import json
from fractions import Fraction as F
from functools import cache
from pathlib import Path


def at(p, x):
    y = F(0)
    for a in reversed(p):
        y = x*y + a
    return y


def coord(v):
    a, b, c = map(F, v)
    return (2*a, 2*a+4*b, -3*a+4*c)


def minus(p,q):
    return tuple(a-b for a,b in zip(p,q))


def plus(p,q):
    return tuple(a+b for a,b in zip(p,q))


def centered(p, left, right):
    mid = (left+right)/2
    radius = (right-left)/2
    # Multiply by common denominator^degree to keep the recursion integral.
    from math import lcm
    den = lcm(mid.denominator,radius.denominator)
    m, r = int(mid*den), int(radius*den)
    coefficients = [p[-1]]
    power = 1
    for a in reversed(p[:-1]):
        power *= den
        next_row = [0]*(len(coefficients)+1)
        next_row[0] = a*power
        for i,b in enumerate(coefficients):
            next_row[i] += m*b
            next_row[i+1] += r*b
        coefficients = next_row
    return coefficients


def strict_sign(p, left, right, remaining=16):
    u, *higher = centered(p,left,right)
    if abs(u) > sum(map(abs,higher)):
        return 1 if u>0 else -1
    assert remaining
    mid = (left+right)/2
    s = strict_sign(p,left,mid,remaining-1)
    assert s == strict_sign(p,mid,right,remaining-1)
    return s


@cache
def sign(p,side):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return 0
    flips=0
    while len(p)>=3:
        rem=p.copy()
        quot=[0]*(len(p)-2)
        for k in reversed(range(len(quot))):
            a=rem[k+2]
            quot[k]=a
            rem[k]-=-2*a
            rem[k+1]-=8*a
            rem[k+2]=0
        if any(rem):
            break
        flips += 1
        p=quot
    band = (F('0.2422'), F('0.242641')) if side=='left' else (F('0.242640'), F('0.24314'))
    return strict_sign(p,*band) * (-1 if side=='left' and flips%2 else 1)


def expected(mode):
    z=(0,0,0)
    h=(0,4,0)
    m=(0,0,4)
    half=(1,1,F(-3,2))
    c=(0,2,0)
    v=(0,2,-2)
    if mode=='L':
        x=[(z,m,F(1,2)),(m,v,1),(c,h,1),(half,plus(half,m),1)]
        s=[(h,plus(h,h),1)]
    else:
        x=[(z,h,1),(half,plus(half,m),F(1,2)),(plus(half,v),plus(half,c),1)]
        s=[(plus(v,v),plus(h,h),1)]
    return (x,s)


def check(key,case):
    mode, side=key.split('-')
    assert case['mode']==mode
    atoms=[tuple(map(coord,a)) for a in case['atoms']]
    numerators=list(map(tuple,case['masses']))
    denominator=tuple(case['den'])
    assert len(atoms)==len(numerators)
    ds=sign(denominator,side)
    assert ds
    for (a,b,c,d,e,f),n in zip(atoms,numerators):
        assert plus(plus(a,b),plus(c,d))==plus(e,f)
        widths=[minus(b,a),minus(d,c),minus(f,e)]
        assert all(sign(x,side)>0 for x in widths)
        assert all(sign(minus(plus(widths[i-1],widths[i-2]),w),side)>=0 for i,w in enumerate(widths))
        assert sign(n,side)==ds
    # On an endpoint there are <= 2*len(atoms) contributions with polynomial
    # denominators of degree <= 2. Clearing their product gives this bound.
    degree_bound=4*len(atoms)+max(len(v)-1 for v in [denominator]+numerators)
    reference=expected(mode)
    endpoints={p for atom in atoms for p in atom}
    endpoints.update(p for bands in reference for a,b,_ in bands for p in (a,b))
    for i in range(degree_bound+1):
        t = (F('0.2424') if side=='left' else F('0.2428')) + F(i,10**8)
        vals={p:at(p,t) for p in endpoints}
        assert len(set(vals.values()))==len(vals)
        den=at(denominator,t)
        delta=({}, {})
        def jump(role,a,b,v):
            a,b=vals[a],vals[b]
            delta[role][a]=delta[role].get(a,0)+v
            delta[role][b]=delta[role].get(b,0)-v
        for (a,b,c,d,e,f), n in zip(atoms,numerators):
            value=at(n,t)
            jump(0,a,b,value/(2*(vals[b]-vals[a])))
            jump(0,c,d,value/(2*(vals[d]-vals[c])))
            jump(1,e,f,value/(vals[f]-vals[e]))
        for role,bands in enumerate(reference):
            for a,b,w in bands:
                jump(role,a,b,-den*w)
        assert all(x==0 for table in delta for x in table.values())
    print(key,len(atoms),'atoms;',degree_bound+1,'exact nodes for all density identities',flush=True)


if __name__=='__main__':
    source = Path(__file__).with_name('six-width-global-couplings.json')
    data = json.loads(source.read_text())
    assert set(data)=={f'{x}-{side}' for x in 'LW' for side in ('left','right')}
    for k,v in data.items():
        check(k,v)
