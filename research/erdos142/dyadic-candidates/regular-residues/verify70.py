"""Exact weighted upper bound for a balanced family omitting a mod-five class."""
from fractions import Fraction as F
HALVES = {
    25:([10,8,12,11,15,13,15,14,18,16,13,13,17],228),
    26:([55,102,102,119,128,136,161,152,152,184,160,128,169],2386),
}
def max_weight(n,w):
    weights=[w[min(i,n-1-i)] for i in range(n)]
    tail=[sum(weights[i:]) for i in range(n+1)]
    prior=[[sum(1<<(i-j*d) for j in range(1,5)) for d in range(1,1+i//4)]
           for i in range(n)]
    best=0
    def walk(i,mask,score):
        nonlocal best
        if score+tail[i]<=best:
            return
        if i==n:
            best=score
            return
        if all(mask&e!=e for e in prior[i]):
            walk(i+1,mask|(1<<i),score+weights[i])
        walk(i+1,mask,score)
    walk(0,0,0)
    return best,sum(weights)
caps=[]
for n,(w,cap) in HALVES.items():
    maximum,total=max_weight(n,w)
    assert maximum==cap
    caps.append(F(total,cap))
    print(f'{n}: total weight {total}, exact independent maximum {maximum}')
bound=512/(2*caps[0]+3*caps[1])
assert bound<70
print('At most four nonempty lanes force L ≤',bound,'<70')
