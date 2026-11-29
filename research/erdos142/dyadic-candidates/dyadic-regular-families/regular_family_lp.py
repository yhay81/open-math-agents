"""Certify balanced fixed-size k-AP-free families using reflection and rational arithmetic."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import json
import subprocess
import sys

import numpy as np
from scipy.optimize import linprog

HERE=Path(__file__).resolve().parent
ENUM=HERE/'regular_families_enum'

def masks(n,k,L):
    data=subprocess.check_output([ENUM,str(n),str(k),str(L)])
    return [int(x) for x in data.splitlines()]

def profile(mask,n):
    return tuple(((mask>>i)&1)+((mask>>(n-1-i))&1) for i in range((n+1)//2))

def integral(values):
    fs=[Fraction(float(v)).limit_denominator(10**8) for v in values]
    den=lcm(*(f.denominator for f in fs))
    ints=[int(f*den) for f in fs]
    g=reduce(gcd,ints,0) or 1
    return [v//g for v in ints]

def certify(n,k,L):
    representatives={}
    for mask in masks(n,k,L):
        representatives.setdefault(profile(mask,n),mask)
    if not representatives:
        return {'L':L,'empty':True},False
    rows=list(representatives)
    a=np.array(rows,dtype=float)
    # A reflected pair of a mask gives the same incidence at mirrored positions.
    # A nonnegative combination with uniform positive coverage suffices.
    sol=linprog(np.zeros(len(rows)),A_eq=a.T,b_eq=np.ones(a.shape[1]),method='highs')
    if sol.success:
        indices=np.flatnonzero(sol.x>1e-10)
        weights=integral(sol.x[indices])
        totals=[sum(w*rows[i][j] for w,i in zip(weights,indices))
                for j in range(a.shape[1])]
        assert min(weights)>0 and max(totals)==min(totals)>0
        return {'L':L,'balanced':[[representatives[rows[i]],w] for i,w in zip(indices,weights)]},True
    assert sol.status==2,sol.message
    # A negative sum with nonnegative product on every profile separates the target.
    w=linprog(np.ones(a.shape[1]),A_ub=-a,b_ub=np.zeros(a.shape[0]),
              bounds=(-1,1),method='highs')
    assert w.success
    weights=integral(w.x)
    assert sum(weights)<0 and min(sum(a*b for a,b in zip(r,weights)) for r in rows)>=0
    return {'L':L,'separating':weights},False

def main():
    table={2:(2,2,2,2),4:(3,3,4,4),8:(4,6,7,7),16:(8,10,13,13),32:(13,18,22,24)}
    output=Path(sys.argv[1])
    results=[]
    for n,ranks in table.items():
        for k,rank in enumerate(ranks,3):
            cert=[]
            if rank<n:
                assert not masks(n,k,rank+1)
            for level in range(rank,0,-1):
                rec,ok=certify(n,k,level)
                cert.append(rec)
                if ok: break
            results.append({'n':n,'k':k,'rank':rank,'regular':level,'certificates':cert})
            print(n,k,rank,level,flush=True)
            output.write_text(json.dumps(results,indent=1)+'\n')

if __name__=='__main__':
    main()
