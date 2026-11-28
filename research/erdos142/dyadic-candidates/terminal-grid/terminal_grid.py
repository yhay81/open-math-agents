"""Find exact positive relations obstructing a strictly convex quadratic terminal shell."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import os

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'


def orbits(q, size):
    remaining = set(combinations(range(q), size))
    while remaining:
        sample = min(remaining)
        orbit = {tuple(sorted((sign*a+b) % q for a in sample)) for b in range(q) for sign in (-1, 1)}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        yield sample, len(orbit)


def rows_for(q, layer, cells):
    n = q*layer
    points = [x for x in range(n) if x//layer in cells]
    index = {x:i for i,x in enumerate(points)}
    found = {}
    for a,b,c in product(points, repeat=3):
        d = (a-3*b+3*c) % n
        e = (3*a-8*b+6*c) % n
        if d not in index or e not in index: continue
        seq = (a,b,c,d,e)
        coeff = Counter()
        for i,w in zip(seq, (1,-4,6,-4,1)):
            coeff[index[i]] += w
        key = tuple(sorted((i,w) for i,w in coeff.items() if w))
        if not key: continue
        # All locations correspond to (index + 1/2)/n in the torus. The
        # quarter point is strict when the endpoints are distinct in one cell.
        strict = a == e and b == d and a != c and a+3*c == 4*b and a//layer == c//layer
        if strict or key not in found:
            found[key] = (seq, strict)
    return points, found


def exact_multipliers(keys, flags):
    columns = len(keys)
    occupied = sorted({i for k in keys for i,w in k})
    equations = [[Fraction(dict(k).get(i,0)) for k in keys] + [Fraction()] for i in occupied]
    equations.append([Fraction(flag) for flag in flags] + [Fraction(1)])
    pivots = []
    for col in range(columns):
        top = len(pivots)
        row = next((j for j in range(top, len(equations)) if equations[j][col]), None)
        if row is None:continue
        equations[top],equations[row] = equations[row],equations[top]
        lead = equations[top][col]
        equations[top] = [x/lead for x in equations[top]]
        for j,eq in enumerate(equations):
            if j != top and eq[col]:
                factor = eq[col]
                equations[j] = [x-factor*y for x,y in zip(eq,equations[top])]
        pivots.append(col)
    if any(not any(row[:-1]) and row[-1] for row in equations):
        raise ValueError('numerical support misses an exact certificate')
    result = [Fraction() for _ in keys]
    for j,c in enumerate(pivots):result[c] = equations[j][-1]
    assert all(y >= 0 for y in result)
    return result


def solve(q, layer, cells):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    points, found = rows_for(q, layer, cells)
    keys = list(found)
    irow,jcol,vals = [],[],[]
    for j,k in enumerate(keys):
        for i,w in k:
            irow.append(i);jcol.append(j);vals.append(w)
        if found[k][1]:
            irow.append(len(points));jcol.append(j);vals.append(1)
    aeq = coo_matrix((vals,(irow,jcol)),shape=(len(points)+1,len(keys))).tocsr()
    result = linprog([1]*len(keys), A_eq=aeq,b_eq=[0]*len(points)+[1],bounds=(0,None),method='highs')
    if result.status == 2: return None
    assert result.success, result.message
    subset = [k for k,y in zip(keys,result.x) if y>1e-9]
    mult = exact_multipliers(subset, [found[k][1] for k in subset])
    return [[list(found[k][0]),y.numerator,y.denominator] for k,y in zip(subset,mult) if y]


def verify(q,layer,cells,cert):
    n = q*layer
    total = Counter(); strict = False
    for seq, num, den in cert:
        assert num>0 and den>0 and len(seq)==5
        assert all(0<=x<n and x//layer in cells for x in seq)
        a,b,c,d,e=seq
        assert (a-3*b+3*c-d)%n==0 and (b-3*c+3*d-e)%n==0
        strict |= a==e and b==d and a!=c and a+3*c==4*b and a//layer==c//layer
        for x,w in zip(seq,(1,-4,6,-4,1)):total[x]+=Fraction(num,den)*w
    assert strict and not any(total.values())


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('q',type=int);ap.add_argument('layer',type=int);ap.add_argument('--verify',action='store_true')
    args=ap.parse_args();q,layer=args.q,args.layer
    path=Path(__file__).with_name(f'terminal-grid-{q}-{layer}.json')
    if args.verify:
        records=json.loads(path.read_text())
    else: records=[]
    for i,(sample,size) in enumerate(orbits(q,q//4+1)):
        if args.verify:
            row=records[i]; assert row['cells']==list(sample) and row['orbit']==size
            cert=row['certificate']
        else:
            cert=solve(q,layer,sample)
            records.append({'cells':list(sample),'orbit':size,'certificate':cert})
        if cert is not None: verify(q,layer,sample,cert)
        print(q,layer,sample,size,'no certificate' if cert is None else f'{len(cert)} exact rows', flush=True)
    if args.verify: assert len(records)==i+1
    else:path.write_text(json.dumps(records,separators=(',',':'))+'\n')


if __name__=='__main__': main()
