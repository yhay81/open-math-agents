from fractions import Fraction as F
from itertools import product

def clip(poly,A,B,C):
    out=[]
    if not poly:return []
    for a,b in zip(poly,poly[1:]+poly[:1]):
        h=A*a[0]+B*a[1]+C; k=A*b[0]+B*b[1]+C
        if h>=0:out.append(a)
        if h*k<0:out.append(tuple((k*z-h*w)/(k-h) for z,w in zip(a,b)))
    return out

def area(poly):
    return abs(sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(poly,poly[1:]+poly[:1])))/2

def centered_form(e,t):
    # y_i=2*a+2*i*d-2*t_i-e_i.
    w=[-2*t[i]-e[i] for i in range(4)]
    sign=[1,-1,-1,1]
    # coefficients of a,d²,d,constant
    return tuple(sum(sign[i]*val(i) for i in range(4)) for val in
                 [lambda i:4*w[i],lambda i:4*i*i,lambda i:4*i*w[i],lambda i:w[i]**2])

def examine(intervals):
    for e in product((0,1),repeat=4):
        for t1,t2,t3 in product(range(2),range(2),range(3)):
            t=(0,t1,t2,t3)
            poly=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1,2)),(F(0),F(1,2))]
            for i,bit in enumerate(e):
                lo,hi=intervals[bit]
                poly=clip(poly,1,i,-t[i]-lo)
                poly=clip(poly,-1,-i,t[i]+hi)
            if not area(poly):continue
            sg=e[0]+e[3]-e[1]-e[2]
            coeff=centered_form(e,t)
            yield e,t,poly,sg,coeff

if __name__=='__main__':
    intervals=[(F(0),F(2,9)),(F(4,9),F(7,9))]
    for e,t,poly,sg,cf in examine(intervals):
        dd=[u[1] for u in poly]
        print(''.join(map(str,e)), ''.join(map(str,t)),min(dd),max(dd),sg,cf)
