"""Independent exact antiderivative for quantized angular widths."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

M = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
data = json.loads((Path(__file__).with_name("bent24.json")).read_text())
scale = data['den']
e = F(37, 500)
u0 = -F(11,100)
seam = 1/(4*e)+u0
thresholds = [(F(1,32),4,F(0)), (F(1,10),F(4,3),F(1,12)),
              (F(5,46),F(1,12),F(5,24)), (F(1),2,F(0))]

def gain(s):
    for until,a,b in thresholds:
        if s <= until:
            return a*s+b

def sum_gain(q):
    """Sum gain(k/M) for 1 <= k <= q."""
    total = 0
    prev = 0
    for until,a,b in thresholds:
        end = min(q, int(until*M))
        total += F(a*(end*(end+1)-prev*(prev+1)), 2*M) + b*(end-prev)
        prev = end
    return total

def antiderivative(z, low):
    """Integral from 0 to z in the variable z = M times physical radius."""
    k = int(z)
    f = z-k
    if low:
        return F(k,4)-F(k*(k-1),M)+f*(F(1,4)-F(2*k,M))
    return sum_gain(k)+f*gain(F(k+1,M))

def integrate(vals,start,left,right,low):
    area = 0
    for i in range(len(vals)-1):
        origin = start+F(i,24)
        a,b = max(origin,left), min(origin+F(1,24),right)
        if b<=a: continue
        def rad(t):
            return M*(F(vals[i],scale)+24*(t-origin)*F(vals[i+1]-vals[i],scale))
        x,y=rad(a),rad(b)
        if x==y:
            width=F(1,4)-F(2*int(x),M) if low else gain(F(-((-x)//1),M))
        else:
            width=(antiderivative(y,low)-antiderivative(x,low))/(y-x)
        area += (b-a)*width
    return area

area = e*(integrate(data['G'],0,0,seam,True)+integrate(data['L'],-F(1,3),u0,1,False))
print(M,area,float(area))
if M==10**6:
    assert area==F(7543016708901581,115447600000000000)
