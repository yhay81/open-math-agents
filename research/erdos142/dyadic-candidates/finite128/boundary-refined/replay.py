"""Replay the two boundary refinements over the already audited local cap table."""
from array import array
import argparse
import importlib.util
from pathlib import Path
folder=Path(__file__).resolve().parent
base=folder.parent/'final-dp'
spec=importlib.util.spec_from_file_location('finite_window_base',base/'replay.py')
cert=importlib.util.module_from_spec(spec);spec.loader.exec_module(cert)
def edge_slices(n,m,d,a,cap):
    limit=(m-1)*d
    # An ordinary interval is partitioned into copies of one certified
    # anchor and one residual interval covered by the small cap table.
    anchors=[115,120,124,127,128,461,1845,7381]
    big=[k for k in anchors if k>=115]
    extended=array('I',cap)
    for v in range(len(cap),limit+1):
        best=min(extended[v-k]+cap[k] for k in anchors)
        if (v-1)%4==0:best=min(best,4*extended[(v-1)//4])
        for k in big:
            q,t=divmod(v,k)
            best=min(best,q*cap[k]+t*extended[q+1]//(q+1))
        extended.append(best)
    def square_gap(v): return (a-v)*(a+1-v)
    delta=0
    for step in range(1,m):
        add=0
        for v in range(1,d+1):
            r=cap[v]
            points=min(step*min(r,a), extended[step*v])
            mean,left=divmod(points,step)
            base=square_gap(min(r,a))
            # square_gap(mean+1)-square_gap(mean) = -2*(a-mean).
            add+=step*(square_gap(mean)-base)-2*left*(a-mean)
        assert add>=0
        delta+=2*(m-step)*add
    return delta


def check(mode):
    allowed={(5,4),(115,67)}
    if mode!='single':
        allowed|={(120,70),(124,73),(127,75),(128,76)}
    if mode=='full':
        rows=dict(tuple(map(int,l.split())) for l in (base/'A003004.txt').read_text().splitlines() if l.strip())
        assert set(rows)==set(range(1,116)) and rows[115]==67
        allowed|=set(rows.items())
    cap=cert.load_proof(base/(mode+'.proof'),10000,allowed)
    n,m,d,a=1<<30,115,7841,4524
    obj=cert.Boundary(cap)
    rhs,gain=obj.fraction(n,m,d,a)
    slope=rhs-obj.fraction(n-1,m,d,a)[0]
    assert slope>0 and 4*(d+1-cap[d+1])>=d
    correction=2*edge_slices(n,m,d,a,cap)
    rhs-=correction
    weights=[cap[d+1]-cap[j] for j in range(1,d+1)]
    assert all(w>=0 for w in weights)
    constant=[0]
    for round_no in range(6):
        prev=constant[-1]
        # Prove the same integer deduction after shifting the whole
        # ambient size. Only the intercept of the linear numerator moves.
        assert n>=(m-1)*d+(round_no+2)*2*m*d
        def ok(c):
            extra=sum(w*max(0,(2*j*m*slope)//gain-c+1+prev)
                      for j,w in enumerate(weights,1))
            return (cap[m]-1)*extra>=gain*c
        lo,hi=prev,10000
        assert ok(lo) and not ok(hi)
        while hi-lo>1:
            mid=(hi+lo)//2
            if ok(mid):lo=mid
            else:hi=mid
        constant.append(lo)
        if lo==prev:break
    inside=[(rhs-2*j*m*slope)//gain-constant[-1] for j in range(1,d+1)]
    def cost(s):
        return gain*s+(cap[m]-1)*sum(w*max(0,s-u) for w,u in zip(weights,inside))
    lo,hi=0,rhs//gain+1
    while hi-lo>1:
        mid=(hi+lo)//2
        if cost(mid)<=rhs:lo=mid
        else:hi=mid
    assert cost(lo)<=rhs<cost(lo+1)
    print(f'{mode}: upper={lo}, doubled slice correction={correction}, uniform deductions={constant}, rejection margin={cost(lo+1)-rhs}')
    return lo

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['single','finite','full'])
    arg=ap.parse_args()
    check(arg.mode)
