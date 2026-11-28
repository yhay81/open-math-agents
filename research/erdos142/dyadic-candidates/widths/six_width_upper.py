"""Upper bound all measurable signed profiles obeying CubeJerry's six-width inequalities.

Couple heights at the same relative cell position. Every integrated constraint
is an exact inequality on cell averages. Negative solver marginals propose
dual multipliers whose final upper bound is checked with integer arithmetic.
"""
from pathlib import Path
from collections import Counter
import argparse
import json
import math
import os
import warnings
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix

def solve(n,h):
    assert n%4==0 and 0<h<=n//2
    lower=n//2
    offsets={'L':0,'W':lower,'P':2*lower,'U':2*lower+h,'V':2*lower+2*h,'M':2*lower+3*h}
    nv=2*lower+4*h
    rhs=[]; rows=[]; ii=[];jj=[];values=[]
    def row(terms,b):
        co=Counter()
        for name,i,v in terms:co[offsets[name]+i]+=v
        r=len(rows); rowdict={i:c for i,c in co.items() if c}
        for col,c in rowdict.items():ii.append(r);jj.append(col);values.append(c)
        rows.append(rowdict);rhs.append(b)
    for i in range(lower):
        row([('L',i,1),('W',i,1)],1)
        row([('L',i,-1),('W',i,-1)],0)
    for t in range(h):
        for f in ('V','M'):row([('P',t,1),('U',t,1),(f,t,2)],2)
        for f,g in [('P','V'),('U','M')]:row([(f,t,-1),(g,t,-1)],0)
    # The two endpoint cells share the variable u in [0,1); their midpoint
    # has the same u whenever the endpoint indices have equal parity.
    for i in range(lower):
        for j in range(i,lower,2):
            t=(i+j)//2
            if t>=h:break
            for lo,up in [('L','U'),('L','P'),('W','V'),('W','M')]:
                row([(lo,i,1),(lo,j,1),(up,t,1)],1)
    for i in range(lower):
        for j in range(i%2,h,2):
            t=n//4+(i+j)//2
            if t>=h:break
            for up,lo,target in [('P','W','V'),('P','W','M'),('M','L','U'),('M','L','P')]:
                row([(up,j,1),(lo,i,2),(target,t,2)],1)
    # Objective in units of 1/(4*n).
    obj=[2]*(2*lower)+[1]*(4*h)
    mat=coo_matrix((values,(ii,jj)),shape=(len(rhs),nv)).tocsr()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',OptimizeWarning)
        answer=linprog(-np.array(obj),A_ub=mat,b_ub=rhs,bounds=(-1,1),method='highs',options={'threads':1})
    assert answer.success,answer.message
    scale=10**8
    numerators=[max(0,round(-d*scale)) for d in answer.ineqlin.marginals]
    # ax≤b and |x_i|≤1 imply c*x≤b*y+sum_i|c_i−(A^T*y)_i|.
    error=[c*scale for c in obj]
    total=0
    for co,b,y in zip(rows,rhs,numerators):
        if not y:continue
        total+=b*y
        for col,c in co.items():error[col]-=c*y
    total+=sum(abs(err) for err in error)
    den=scale*4*n
    result={'n':n,'h':h,'upper_numerator':total,'upper_denominator':den,
            'display':total/den,'solver_objective':-answer.fun/(4*n),
            'dual_numerators':[[i,int(v)] for i,v in enumerate(numerators) if v]}
    return result
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('h',type=int,nargs='+')
    args=parser.parse_args()
    for h in args.h:
        d=solve(args.n,h)
        path=Path(__file__).parent/f'lp-upper-{args.n}-{h}.json'
        path.write_text(json.dumps(d,separators=(',',':')))
        print(h,args.n,d['display'],flush=True)
