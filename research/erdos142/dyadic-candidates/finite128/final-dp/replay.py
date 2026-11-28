"""Audit an integer cap proof and reproduce an exact boundary-window certificate."""
from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import argparse

def load_proof(path, end, premises=None):
    if premises is None: premises = {(5,4),(115,67)}
    cap=list(range(end+1))
    for line in path.read_text().splitlines():
        op, ns, vs, *args=line.split()
        n,value=int(ns),int(vs)
        args=list(map(int,args))
        if op=='given':
            if n==122 and value==72 and (120,70) in premises:
                assert cap[120]+2==72
            else:
                assert (n,value) in premises
            assert not args
        elif op=='mono':
            assert not args and n<end and value==cap[n+1]
        elif op=='add':
            a,=args
            assert 0<a<n and value==cap[a]+cap[n-a]
        elif op=='delete':
            m,q=args
            assert m>=1 and q>=1 and q*m<=n and q+1<=end
            assert value==q*cap[m]+(n-q*m)*cap[q+1]//(q+1)
        elif op=='order':
            m,blocks,j=args
            assert n==m*blocks and 1<=j<=cap[m]
            rank=cap[m]
            left=next(x for x in range(1,m+1) if cap[x]>=j)
            right=m+1-next(x for x in range(1,m+1) if cap[x]>=rank+1-j)
            assert blocks>4*(right-left+1) and value==blocks*rank-1
        else: raise AssertionError(op)
        assert 1<=n<=end and value<cap[n]
        cap[n]=value
    assert all(x<=y for x,y in zip(cap,cap[1:]))
    return cap

class Boundary:
    def __init__(self, cap):
        self.cap=cap
        self.sum=[0,*accumulate(cap[1:])]
        self.squares=[0,*accumulate(v*v for v in cap[1:])]
    def fraction(self,n,m,d,a):
        k=5; r=self.cap[m]
        assert d>=m>=2 and n>=(m-1)*d and (k-1)*(d+1-self.cap[d+1])>=d
        aa=m*(m-1)//2; bb=m*(m-1)*(m+1)//6
        size=bisect_right(self.cap,a,lo=1,hi=d+1)-1
        p_sum=size*a*(a+1)-(2*a+1)*self.sum[size]+self.squares[size]
        edge=max(0,a-self.cap[d+1])
        cost=a*(a+1)*(aa*n+bb*d)-2*bb*p_sum-(aa*n-bb*d)*edge*(edge+1)
        dJ=m*(r-1)*d+m*(m-1)-(r-1)*(d+1-self.cap[d+1])
        gain=(d+1)*(2*(2*a+1)*aa-dJ)
        assert gain>0
        return 2*cost,gain
def check_small():
    for k in (3,4,5):
        ranks=[]
        for n in range(16):
            best=0
            for mask in range(1<<n):
                if mask.bit_count()<=best:continue
                if any(all((mask>>(a+j*d))&1 for j in range(k))
                       for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)):continue
                best=mask.bit_count()
            ranks.append(best)
        for n in range(1,16):
            for m in range(1,n+1):
                for q in range(1,min(n//m,14)+1):
                    assert ranks[n]<=q*ranks[m]+(n-q*m)*ranks[q+1]//(q+1)
if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['single','finite','full'])
    parser.add_argument('--small', action='store_true')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    premises = {(5,4),(115,67)}
    if args.mode != 'single':
        premises |= {(120,70),(124,73),(127,75),(128,76)}
    if args.mode == 'full':
        table = dict(tuple(map(int,line.split())) for line in
                     (folder/'A003004.txt').read_text().splitlines() if line.strip())
        assert set(table) == set(range(1,116)) and table[115] == 67
        premises |= set(table.items())
    ranks = load_proof(folder/(args.mode+'.proof'),10000,premises)
    if args.small:
        check_small()
    d,a = (7380,4258) if args.mode == 'single' else (7841,4524)
    expected = {
        'single': Fraction(42550444809005035840,68685984323),
        'finite': Fraction(72048575139939169040,116302674843),
        'full': Fraction(72048568725578791640,116302674843)
    }
    exact = Fraction(*Boundary(ranks).fraction(1 << 30,115,d,a))
    assert exact == expected[args.mode]
    print(f'{args.mode}: D={d}, a={a}, U(D+1)={ranks[d+1]}, fraction={exact}, upper={int(exact)}')
