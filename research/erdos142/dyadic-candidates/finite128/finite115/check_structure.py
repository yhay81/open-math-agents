"""Reconstruct all physical endpoint cases and their projected search groups."""
from pathlib import Path
from itertools import combinations_with_replacement
import argparse
import re
import subprocess

cli=argparse.ArgumentParser()
cli.add_argument('solver', type=Path)
cli.add_argument('length', type=int, choices=(108,112,115))
cli.add_argument('transcript', nargs='?', type=Path)
args=cli.parse_args()
n=args.length
target={108:66,112:67,115:68}[n]
anchor={108:104,112:108,115:112}[n]
anchor_bound={104:64,108:65,112:66}
folder=Path(__file__).resolve().parent
claims=dict(tuple(map(int,s.split())) for s in (folder/'proposed.txt').read_text().splitlines())
caps=[0]
for k in range(1,n):
    u=claims[k] if k<=101 else k
    for a,upper in anchor_bound.items():
        if k<=a<=anchor:
            u=min(u,upper)
    u=min([u]+[caps[j]+caps[k-j] for j in range(1,k//2+1)])
    caps.append(u)

for file in ('chain.cpp','verify115.cpp'):
    source=(folder/file).read_text()
    m=re.search(r'internal_cap\[102\]\s*=\s*\{([^}]+)\}',source)
    assert m and list(map(int,m[1].split(','))) == [0]+[claims[k] for k in range(1,102)]
def shapes(k):
    for step in range(1,128//(k-1)+1):
        if (k-1)*step>=128:
            break
        shape=sum(1<<(i*step) for i in range(k))
        for start in range(128-(k-1)*step):
            yield shape<<start
def reflection(mask,length):
    return sum((1<<(length-1-i)) for i in range(length) if mask>>i & 1)
board=(1<<128)-1
host=(1<<n)-1
width=n-anchor
patterns=[]
for pattern in range(1<<width):
    if any((pattern&((1<<k)-1)).bit_count()<target-caps[n-k] for k in range(1,width+1)):
        continue
    if any(all(pattern>>(a+i*d) & 1 for i in range(5)) for d in range(1,(width-1)//4+1) for a in range(width-4*d)):
        continue
    patterns.append(pattern)
windows=[]
for k in range(5,n):
    if any(caps[j]+caps[k-j]<=caps[k] for j in range(1,k//2+1)):
        continue
    windows.extend((shape,caps[k]) for shape in shapes(k))
cases={}
for li,ri in combinations_with_replacement(range(len(patterns)),2):
    present=patterns[li] | reflection(patterns[ri],n)
    end=((1<<width)-1) | reflection((1<<width)-1,n)
    absent=(board^host) | (end&~present)
    good=True
    while good:
        old=present|absent
        for mask,u in windows:
            a=(present&mask).bit_count()
            outside=board&~(mask|absent)
            if a>u or outside.bit_count()<target-u:
                good=False;break
            if a==u:
                absent|=mask&~present
            if outside.bit_count()==target-u:
                present|=outside
            if present&absent:
                good=False;break
        if present|absent==old:
            break
    if good:
        cases[li,ri]=present,absent
exe=[str(args.solver.resolve()),str(n),str(target)]
actual={}
for s in subprocess.check_output([*exe,'--cases'],text=True).splitlines():
    pair,on,off=s.split()
    actual[tuple(map(int,pair.split(':')))]=int(on,16),int(off,16)
assert actual==cases, (set(actual)^set(cases),n)
layers=[sum(1<<i for i in range(p,128,2)) for p in range(2)]
def project(mask,parity):
    return sum(1<<i for i in range(64) if mask>>(2*i+parity)&1)
odd_shapes=[]
for d in range(1,32,2):
    for a in range(128-4*d):
        odd_shapes.append(sum(1<<(a+i*d) for i in range(5)))
keys={}
for (li,ri),(on,off) in cases.items():
    for parity in range(1 if n%2==0 and li==ri else 2):
        p,yes,no=parity,on,off
        if n%2==0 and p==1:
            p,yes,no=0,reflection(on,n),reflection(off,n)|(board^host)
        extra=set()
        for row in odd_shapes:
            if row&no:
                continue
            undecided=row&~yes
            if not undecided&~layers[p]:
                extra.add(project(undecided,p))
        keys[li,ri,parity]=(p,project(yes,p),project(no,p),tuple(sorted(extra)))
indices={key:i for i,key in enumerate(sorted(set(keys.values())))}
mapping={label:indices[key] for label,key in keys.items()}
meta=subprocess.check_output([*exe,'--groups'],text=True).strip()
assert meta==f'GROUPS {len(indices)} branches {len(mapping)}'
if args.transcript:
    seen={}
    for line in args.transcript.read_text().splitlines():
        m=re.fullmatch(r'(\d+):(\d+) ([01]) group=(\d+) primary=\d+ unresolved=0',line)
        if m:
            left,right,p,g=map(int,m.groups())
            assert (left,right,p) not in seen
            seen[left,right,p]=g
    assert seen==mapping, 'transcript group membership differs'
print(f'{n} sites, target {target}. All {len(cases)} physical endpoint pairs, {len(mapping)} parity cases and {len(indices)} projected groups reconstructed independently.'+
      (' Every transcript row has the correct group.' if args.transcript else ''))
