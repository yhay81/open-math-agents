from pathlib import Path
from fractions import Fraction
import json,sys
from six_width_upper import solve
p=Path(__file__).parent
n=int(sys.argv[1]); out=[]
for h in range(n//2+1):
    if h==0:
        # The one lower interval has length at most one half on half the heights.
        out.append((Fraction(1,4),0));continue
    f=p/f'lp-upper-{n}-{h}.json'
    if f.is_file():d=json.loads(f.read_text())
    else:
        d=solve(n,h)
        f.write_text(json.dumps(d,separators=(',',':')))
    out.append((Fraction(d['upper_numerator'],d['upper_denominator']),h))
    if h%8==0:print('tested',h,'of',n//2,flush=True)
v,h=max(out)
dest=p/f'global-{n}.json'
dest.write_text(json.dumps({'n':n,'h_max':h,'numerator':v.numerator,'denominator':v.denominator,'decimal':float(v)}))
print('maximum certified upper',float(v),v,'support',h,'/',n,flush=True)
