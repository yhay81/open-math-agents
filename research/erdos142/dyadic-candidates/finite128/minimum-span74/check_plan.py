"""Rebuild all endpoint cases, quarter cardinalities and 1,024-row pieces."""
import argparse
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import os
import subprocess

cli=argparse.ArgumentParser()
cli.add_argument('n',type=int,choices=[125,126,127,128])
cli.add_argument('--width',type=int,default=4)
cli.add_argument('--solver',type=Path,default=Path('verify'))
cli.add_argument('--counter',type=Path,default=Path('quarters'))
cli.add_argument('--plan',type=Path)
cli.add_argument('--transcript',type=Path)
args=cli.parse_args()
n=args.n
target=74
dense=(target+1)//2
assert 1<=args.width<=13
prefix_file=Path(__file__).resolve().parent/'prefix115.txt'
prefix=dict(tuple(map(int,line.split())) for line in prefix_file.read_text().splitlines())
bounds=[0]
for k in range(1,n):
    u=prefix.get(k,k)
    anchors={120:70,123:72,124:73,125:73,126:73,127:73}
    u=min([u]+[a for m,a in anchors.items() if k<=m<n])
    bounds.append(min([u]+[bounds[t]+bounds[k-t] for t in range(1,k)]))
board=(1<<128)-1
host=(1<<n)-1
def progressions(length):
    for step in range(1,128//(length-1)+1):
        span=step*(length-1)
        if span>=128:break
        base=sum(1<<(i*step) for i in range(length))
        for start in range(128-span):yield base<<start
edges=list(progressions(5))
def reverse(s):
    return sum(1<<(n-j-1) for j in range(n) if (s>>j)&1)
def compress(s,start,step):
    return sum(1<<j for j,t in enumerate(range(start,128,step)) if (s>>t)&1)
def propagate(yes,no,windows):
    while True:
        previous=yes|no
        for w,u in windows:
            present=(yes&w).bit_count()
            outside=board&~(w|no)
            count=outside.bit_count()
            if present>u or count<target-u:return
            if present==u:no|=w&~yes
            if count==target-u:yes|=outside
            if yes&no:return
        if yes|no==previous:return yes,no
width=args.width
end=(1<<width)-1
patterns=[s for s in range(1<<width)
    if not any(s&e==e for e in edges if e<=end)
    and all((s&((1<<j)-1)).bit_count()>=target-bounds[n-j] for j in range(1,width+1))]
windows=[(w,bounds[k]) for k in range(5,n)
         if all(bounds[t]+bounds[k-t]>bounds[k] for t in range(1,k))
         for w in progressions(k)]
first=(1<<64)-1
windows.extend([(first,39),(first<<(n-64),39)])
for residue in range(5):
    windows.append((sum(1<<i for i in range(n) if i%5!=residue),68))
host_ends=end|reverse(end)
cases={}
for left,right in combinations_with_replacement(range(len(patterns)),2):
    yes=patterns[left]|reverse(patterns[right])
    v=propagate(yes,(board^host)|(host_ends^yes),windows)
    if v:cases[left,right]=v
exe=[str(args.solver.resolve()),str(n),str(target)]
env=dict(os.environ,WIDTH=str(width))
out=subprocess.check_output([*exe,'--cases'],text=True,env=env)
reported={tuple(map(int,label.split(':'))):(int(y,16),int(z,16))
          for label,y,z in (line.split() for line in out.splitlines())}
assert cases==reported
grouped={}
owners={}
orientations=0
for (left,right),(yes,no) in cases.items():
    def tie_cost(p):
        fixed=sum(1 for i in range(p,n,2) if (yes>>i)&1)
        optional=sum(1 for i in range(p,n,2) if not ((yes|no)>>i)&1)
        k=target//2-fixed
        return comb(optional,k) if 0<=k<=optional else 0
    owner=0 if n%2==0 and left==right else int(tie_cost(1)<tie_cost(0))
    for p in range(1 if n%2==0 and left==right else 2):
        orientations+=1
        if n%2==0 and p==1:
            h=0
            on,off=reverse(yes),reverse(no)|(board^host)
        else:h,on,off=p,yes,no
        layer=sum(1<<j for j in range(h,128,2))
        extra={compress(e&~on,h,2) for e in edges if not e&off and e&layer and e&~layer and not (e&~on)&~layer}
        key=(h,compress(on,h,2),compress(off,h,2),tuple(sorted(extra)))
        grouped.setdefault(key,(on,off))
        owners[key]=owners.get(key,False) or p==owner
meta=subprocess.check_output([*exe,'--groups'],text=True,env=env).strip()
assert meta==f'GROUPS {len(grouped)} branches {orientations}'
records=[]
quarter_cache={}
for key,(on,off) in sorted(grouped.items()):
    h=key[0]
    indices=[]
    for r in [h,h+2]:
        site=sum(1<<j for j in range(r,128,4))
        selectable=site&~off
        forced=compress(on&site,r,4)
        optional=compress(selectable&~on,r,4)
        forbidden=tuple(sorted({compress(e&~on,r,4) for e in edges if not e&~(selectable|on)}))
        signature=(forced,optional,forbidden)
        if signature not in quarter_cache:quarter_cache[signature]=len(quarter_cache)
        indices.append(quarter_cache[signature])
    records.append((h,indices,owners[key]))
if args.plan:
    raw=args.plan.read_text()
else:
    raw=subprocess.check_output([*exe,'--pieces'],text=True,env=env)
queries=[]
for forced,optional,forbidden in quarter_cache:
    queries.append(' '.join(map(str,(dense-22,forced,optional,len(forbidden),*forbidden))))
out=subprocess.check_output([str(args.counter.resolve())],text=True,input='\n'.join(queries)+'\n')
counts=[list(map(int,line.split())) for line in out.splitlines()]
assert len(counts)==len(queries) and all(len(c)==33 for c in counts)
expected=[]
for g,(p,indices,tie) in enumerate(records):
    for q in range(2):
        source,partner=counts[indices[q]],counts[indices[1-q]]
        for j in range(dense-22,23):
            if not partner[j]:continue
            for i in range(dense-22,23):
                if not source[i] or not dense+int(not tie)<=i+j<=min(40,bounds[(n+1-p)//2]):continue
                if source[i]>partner[j] or (q and source[i]==partner[j]):continue
                for lo in range(0,source[i],1024):
                    expected.append((len(expected),g,q,j,i,lo,min(lo+1024,source[i])))
def pieces(raw):
    return [tuple(map(int,line.split()[1:])) for line in raw.splitlines() if line.startswith('PIECE ')]
assert expected==pieces(raw)
assert raw.splitlines()[-1]==f'TOTAL_PIECES {len(expected)} groups {len(records)} cases {orientations}'
print(f'{n} sites, cardinality {target}, endpoint width {width}. {len(cases)} reflected endpoint pairs, '
      f'{orientations} parity cases, {len(records)} groups, {len(queries)} distinct quarter hypergraphs; '
      f'all {len(expected)} pieces agree with direct cardinality enumeration.')
if args.transcript:
    observed=pieces(args.transcript.read_text())
    assert len(observed)==len(expected) and all(row[:-1]==key and row[-1]>=0 for key,row in zip(expected,observed))
    print(f'All {len(expected)} pieces matched the completed transcript, covering {sum(x[-1] for x in observed):,} dense masks.')
