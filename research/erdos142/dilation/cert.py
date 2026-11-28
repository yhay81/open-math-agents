from pathlib import Path
from fractions import Fraction
from collections import Counter
def extract(file):
 rows=[]
 for l in Path(file).read_text().splitlines()[1:]:
  if ' >= ' not in l: continue
  vals=l.split(); nam,p=vals[:2];sep=vals.index('>=')
  left=list(map(int,vals[2:sep]));right=list(map(int,vals[sep+1:]));rows.append((nam,Fraction(p),left,right))
 return rows
def validate(rows):
 out=Counter()
 for n,p,l,r in rows:
  assert n in ('two','sub','mon') and p>=0
  if n=='two':assert l==[sum(r)+max(r)]
  if n=='sub':assert sum(l)==r[0]
  if n=='mon':assert l[0]>=r[0]
  for i in l:out[i]+=p
  for i in r:out[i]-=p
 return {i:k for i,k in out.items() if k}
if __name__=='__main__':import sys;print(validate(extract(sys.argv[1])))
