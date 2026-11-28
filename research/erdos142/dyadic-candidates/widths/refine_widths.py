"""Refine the continuous support region using only cells still eligible at a coarse scale."""
from fractions import Fraction as Q
from pathlib import Path
import json,sys
from six_width_upper import solve
root=Path(__file__).parent
def upper(n,h):
    if h==0:return Q(1,4)
    d=json.loads((root/f'lp-upper-{n}-{h}.json').read_text())
    return Q(d['upper_numerator'],d['upper_denominator'])
def retained(n,hs,threshold):
    keep=[]
    for a in hs:
        l,r=upper(n,a),upper(n,a+1)
        if max(l,r)<threshold:continue
        lo,hi=Q(a,n),Q(a+1,n)
        if min(l,r)<threshold:
            crossing=(a+(threshold-l)/(r-l))/n
            if l<r:lo=crossing
            else:hi=crossing
        keep.append((lo,hi))
    return keep
def cells(n,intervals):
    return sorted({i for a,b in intervals for i in range(int(a*n), min(n//2, int(b*n)+1))})
def samples(cells):
    return sorted({h for c in cells for h in (c,c+1)})
if __name__=='__main__':
    prev,n=map(int,sys.argv[1:]); threshold=Q(304097,1000000)
    prior=root/f'refined-{prev}.json'
    hs=json.loads(prior.read_text())['cells'] if prior.exists() else list(range(prev//2))
    intervals=retained(prev,hs,threshold)
    candidate=cells(n,intervals)
    print('need',samples(candidate),'using continuous cutoff intervals',str((float(min(a for a,b in intervals)),float(max(b for a,b in intervals)))),flush=True)
    for h in samples(candidate):
        f=root/f'lp-upper-{n}-{h}.json'
        if not f.exists():
            d=solve(n,h);f.write_text(json.dumps(d,separators=(',',':')))
        print(h, float(upper(n,h)),flush=True)
    v=max(map(lambda h:upper(n,h),samples(candidate)))
    assert v>=threshold
    (root/f'refined-{n}.json').write_text(json.dumps({'previous':prev,'n':n,'cells':candidate,'numerator':v.numerator,'denominator':v.denominator,'display':float(v)}))
    print('global bound',v,float(v),flush=True)
