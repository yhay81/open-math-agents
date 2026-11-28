"""Check all box, length and order conditions on the proposed optimal face."""
from itertools import combinations
from signed_sumset_exact import Q,o,one,root
h=(6+2*root)/21; c=h/2;v=1-2*h;m=5*h-2
r=one/(h+m/2);p=(1-h)*r;q=h*r;w=m*r/2;amax=w+q*v
def expr(*values):return tuple(v if isinstance(v,Q) else Q(one.a*v) for v in values)
def add(*fs):return tuple(map(sum,zip(*fs)))
def mul(f,k):return tuple(x*k for x in f)
def minus(f,g):return add(f,mul(g,-1))
def eval_(f,x):return f[0]+sum((a*b for a,b in zip(f[1:],x)),o)
def solve(rows):
    n=len(rows); mat=[list(f[1:])+[-f[0]] for f in rows]
    for i in range(n):
        j=next((j for j in range(i,n) if mat[j][i]!=o),None)
        if j is None:return
        mat[i],mat[j]=mat[j],mat[i];factor=mat[i][i]
        mat[i]=[v/factor for v in mat[i]]
        for j in range(n):
            if j==i:continue
            factor=mat[j][i]
            if factor!=o:mat[j]=[a-factor*b for a,b in zip(mat[j],mat[i])]
    return [row[-1] for row in mat]
def verify(domain,goals):
    n=len(domain[0])-1;tested=0
    for subdomain in combinations(domain,n):
        x=solve(subdomain)
        if x is not None and all(eval_(f,x)>=o for f in domain):
            assert all(eval_(f,x)>=o for f in goals),(x,[eval_(f,x) for f in goals])
            tested+=1
    assert tested
    return tested
if __name__=='__main__':
    onef=expr(1,0,0,0,0);t=expr(0,1,0,0,0);a=expr(0,0,1,0,0);u=expr(0,0,0,1,0);z=expr(0,0,0,0,1)
    const=lambda x:mul(onef,x)
    b=minus(const(w),a)
    U=add(onef,mul(a,-2),mul(t,-2*p));P=add(mul(b,2),const(q-1),mul(t,2*q))
    V0=mul(add(const(2),mul(U,-1),mul(P,-1)),one/2)
    V1=add(onef,mul(b,-2),mul(t,-2*q));M=add(mul(a,2),const(p-1),mul(t,2*p))
    central=[u,z,add(mul(minus(t,const(m)),2*r),mul(add(u,z),-1)),add(mul(minus(const(v),t),2*r),mul(add(u,z),-1)),add(mul(minus(onef,V0),2),mul(add(u,z),-1))]
    fixed=[u,mul(u,-1),z,mul(z,-1)]
    for x,y,slacks,fields in [
      (o,m,fixed,(U,P,V0,M)),
      (m,v,central,(minus(U,u),minus(P,z),add(V0,mul(add(u,z),one/2)),add(V0,mul(add(u,z),one/2)))),
      (v,c,fixed,(U,P,V1,V1)),(c,h,fixed,(U,U,V1,V1))]:
        A,B,C,D=fields
        goals=[add(onef,e) for e in fields]+[minus(onef,e) for e in fields]+[minus(A,B),minus(C,D),add(B,C),add(A,D)]
        domain=[a,minus(const(amax),a),minus(t,const(x)),minus(const(y),t)]+slacks
        count=verify(domain,goals)
        print('upper region',round(float(x),6),round(float(y),6),count,'vertex checks')
    # Lower core/tail, delta=u. Suppress unused z coordinate.
    for x,y,dbc,fields in [(o,h,mul(u,-1),(add(a,mul(t,p)),add(b,mul(t,q)))),
       (h,one/2,minus(mul(minus(t,const(h)),r),u),(add(a,mul(t,p),mul(u,-1)),add(onef,mul(a,-1),mul(t,-p),u)))]:
        domain=[a,minus(const(amax),a),minus(t,const(x)),minus(const(y),t),u,dbc,z,mul(z,-1)]
        goals=[add(onef,e) for e in fields]+[minus(onef,e) for e in fields]+[add(*fields),minus(onef,add(*fields))]
        print('lower region',verify(domain,goals),'vertex checks')
