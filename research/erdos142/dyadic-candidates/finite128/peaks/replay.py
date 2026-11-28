"""Add the positive surplus from every required rise and fall of a sliding window."""
from fractions import Fraction
from array import array
from pathlib import Path
import argparse
import importlib.util

here=Path(__file__).resolve().parent
base=here.parent/'final-dp'
stage=here.parent/'boundary75'

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

previous=load('finite_bound_refined',stage/'replay.py')
base_proof=previous.cert

def ceil_div(a,b):
    return -((-a)//b)

def constants(r, elementary=False):
    # The prefix through 101 is certified by the sibling linear search.
    # The independent cap r5(104)<=64 supplies the last three values.
    if elementary:
        short=[n-n//5 for n in range(105)]
    else:
        raw=list(tuple(map(int,l.split())) for l in (here.parent/'peak-prefix/short.txt').read_text().splitlines())
        assert [n for n,_ in raw[:101]]==list(range(1,102))
        short=[0]+[v for _,v in raw[:101]]+[64]*3
    wait=[0]
    for q in range(1,r+1):
        length=next((i for i,h in enumerate(short) if h>=q),len(short))
        wait.append(max(0,length-q))
    curve=[]
    for h in range(r+1):
        weights=sorted((j*(r-j-1) for j in range(h)),reverse=True)+[0]
        # There are exactly w[q-1]-w[q] positive integer thresholds
        # whose superlevel interval comprises q consecutive levels.
        extra=sum((weights[q-1]-weights[q])*wait[q] for q in range(1,h+1))
        curve.append(2*(sum(weights)+extra))
    C=max(Fraction(curve[-1]-curve[h],r-h) for h in range(r))
    assert all(Fraction(curve[h])>=curve[-1]-C*(r-h) for h in range(r+1))
    return curve[-1],C

def extend_caps(cap,end):
    values=array('I',cap)
    for n in range(len(values),end+1):
        best=n
        for k in (115,120,124,127,128,461,1845,7381):
            best=min(best,values[n-k]+values[k])
            q,t=divmod(n,k)
            best=min(best,q*values[k]+t*values[q+1]//(q+1))
        if n%4==1:best=min(best,4*values[(n-1)//4])
        values.append(best)
    # A superset interval also supplies a valid cap for every shorter interval.
    for i in range(len(values)-2,-1,-1):
        if values[i+1]<values[i]:values[i]=values[i+1]
    return values

def check(mode,d=18451,a=10644,elementary=False):
    n,m=1<<30,115
    allowed={(5,4),(115,67)}
    if mode!='single':allowed|={(120,70),(124,73),(127,75),(128,75)}
    if mode=='full':
        allowed|={tuple(map(int,l.split())) for l in (base/'A003004.txt').read_text().splitlines()}
    proof_path=(base if mode=='single' else stage)/(mode+'.proof')
    U=base_proof.load_proof(proof_path,10000,allowed)
    extended=extend_caps(U,(m-1)*d)
    U=extended[:d+2]
    r=U[m];L=d+1
    assert 4*(L-U[L])>=d
    b=base_proof.Boundary(U)
    rhs,g=b.fraction(n,m,d,a)
    P=rhs-b.fraction(n-1,m,d,a)[0]
    rhs-=2*previous.edge_slices(n,m,d,a,extended)
    weights=[U[L]-U[j] for j in range(1,d+1)]
    B,C=constants(r,elementary); cnum,cden=C.numerator,C.denominator
    denominators=[ceil_div(n,t)+m-1 for t in range(1,d+1)]
    # Add the occupancy shortage of the two truncated ends in each t-lane.
    # No numerical table is needed on the elementary branch.
    if elementary:
        lane_caps=[min(U[v],v-v//5) for v in range(m)]
    else:
        known=[0]+[int(line.split()[1]) for line in (here.parent/'peak-prefix/short.txt').read_text().splitlines()]
        known+=[64]*3
        lane_caps=[min(U[v],known[v] if v<len(known) else 64+v-104) for v in range(m)]
    I=[v for v in range(1,m) if lane_caps[v]<=r-1]
    edge_count=2*len(I)
    edge_sum=2*sum(lane_caps[v] for v in I)
    assert min(denominators)>edge_count and n//d>=m
    def rise_from_sum(t,sum_peaks):
        # B(h) and the sum of its lower bounds are integers.
        return max(0,ceil_div(t*B*cden-cnum*(r*t-sum_peaks),cden))
    def peaks(s):
        return 2*sum((L-t)*rise_from_sum(t,max(ceil_div(m*s,q),ceil_div(m*s-t*edge_sum,q-edge_count)))
                     for t,q in enumerate(denominators,1))
    def largest_safe(lo,hi,ok):
        assert ok(lo) and not ok(hi)
        while hi-lo>1:
            mid=(lo+hi)//2
            if ok(mid):lo=mid
            else:hi=mid
        return lo
    # Reproduce the previous global deductions without any peak term.
    old=0
    for it in range(6):
        assert n>= (m-1)*d+(it+2)*2*m*d
        c=largest_safe(old,10000,lambda c:
            (r-1)*sum(w*max(0,(2*j*m*P)//g-c+1+old) for j,w in enumerate(weights,1))>=g*c)
        if c==old:break
        old=c
    inside=[(rhs-2*j*m*P)//g-old for j in range(1,d+1)]
    def cost(s,preceding):
        return g*s+(r-1)*sum(w*max(0,s-u) for w,u in zip(weights,preceding))+peaks(s)
    first=largest_safe(0,rhs//g+1,lambda s:cost(s,inside)<=rhs)
    print(mode,'D',d,'a',a,'B(r)',B,'supporting slope',C,'old deduction',old,'first improved upper',first,
          'additional doubled term',peaks(first+1))
    rounds=5
    width=2*m*d
    prior=old
    history=[]
    intercept=rhs-P*n
    for it in range(rounds):
        xmin=n-(rounds-it)*width
        assert xmin-width >= (m-1)*d+8*width
        def uniform_rise(c):
            left_num=m*(P*xmin+intercept-g*c)
            right_num=m*(rhs-g*c)
            assert min(left_num,right_num)>0
            total=0
            for t in range(1,d+1):
                # The quotient of these two affine functions of x is
                # monotone, so one endpoint minimizes it on [xmin,n].
                low=ceil_div(t*left_num,g*(xmin+m*t-1))
                high=ceil_div(t*right_num,g*(n+m*t-1))
                offset=t*edge_sum*g
                assert min(left_num,right_num)>offset
                improved_left=ceil_div(t*(left_num-offset),g*(xmin+(m-edge_count)*t-1))
                improved_right=ceil_div(t*(right_num-offset),g*(n+(m-edge_count)*t-1))
                lower_peak=max(min(low,high),min(improved_left,improved_right))
                total+=(L-t)*rise_from_sum(t,lower_peak)
            return 2*total
        def budget(c):
            edges=(r-1)*sum(w*max(0,(2*j*m*P)//g-c+1+prior)
                            for j,w in enumerate(weights,1))
            return edges+uniform_rise(c)>=g*c
        c=largest_safe(prior,200000,budget)
        history.append(c)
        prior=c
    inside=[(rhs-2*j*m*P)//g-prior for j in range(1,d+1)]
    final=largest_safe(0,rhs//g+1,lambda s:cost(s,inside)<=rhs)
    print(mode,'uniform peak deductions',history,'final upper',final,
          'integer rejection margin',cost(final+1,inside)-rhs)
    return final

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['single','finite','full'])
    ap.add_argument('--D',type=int,default=18451)
    ap.add_argument('--a',type=int,default=10644)
    ap.add_argument('--elementary',action='store_true')
    args=ap.parse_args()
    check(args.mode,args.D,args.a,args.elementary)
