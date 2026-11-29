"""Progression constraints and a bounded sequential prefix counter."""

def witnesses(n,k):
    return [(a,d) for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]

def clauses(n,k,h,minimum):
    out=[]
    def put(*lits):
        if True in [v for v in lits if isinstance(v,bool)]: return
        out.append(tuple(v for v in lits if not isinstance(v,bool)))
    def neg(x):return not x if isinstance(x,bool) else -x
    def count(i,t):
        if t<=0: return True
        if t>h or t>i: return False
        return n+i*h+t
    for a,d in witnesses(n,k):put(*(1+a+j*d for j in range(k)))
    for i in range(n):
        v=i+1
        # Prefix i+1 has at least t holes iff prefix i already does, or
        # the current site is a hole and prefix i already has t-1 holes.
        for t in range(1,min(i+1,h+1)+1):
            x=count(i+1,t); a=count(i,t); b=count(i,t-1)
            put(neg(a),x);put(-v,neg(b),x);put(neg(x),a,v);put(neg(x),a,b)
    put(count(n,h))
    # Redundant, independently justified rank cuts at each jump.
    for width in range(1,n+1):
        cost=minimum[width]
        if cost==minimum[width-1]:continue
        for i in range(n-width+1):
            for t in range(min(i,h)+1):
                put(neg(count(i,t)),count(i+width,t+cost))
    return n+(n+1)*h,out

