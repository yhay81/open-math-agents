"""Exact rational certificates for the one-arc tripling test (no third-party packages)."""
from fractions import Fraction as Q

def T(x):
    z=3*x
    return min(abs(z-k) for k in range(3))

def inverse(word,x):
    for b in reversed(word):
        x=(1-x)/3 if b=='H' else x/3
    return x

def fixed(word):
    z=inverse(word,Q(0))
    return z/(1-(inverse(word,Q(1))-z))

def tarjan(adj):
    nr={};low={};s=[];active=set();comps=[]
    def visit(v):
        nr[v]=low[v]=len(nr);s.append(v);active.add(v)
        for u in adj[v]:
            if u not in nr:
                visit(u);low[v]=min(low[v],low[u])
            elif u in active:low[v]=min(low[v],nr[u])
        if low[v]==nr[v]:
            c=set()
            while True:
                u=s.pop();active.remove(u);c.add(u)
                if u==v:break
            comps.append(c)
    for v in adj:
        if v not in nr:visit(v)
    return comps

def certificate(r):
    pts={Q(0),Q(1,6),Q(1,3),Q(1,2)}
    x=r
    while x not in pts:
        pts.add(x);x=T(x)
    ss=sorted(pts)
    # Singletons and open cells. Each edge denotes nonempty intersection of
    # an image with the target. Endpoint forward orbits form a finite set.
    cells=[(x,x) for x in ss if x<=r]+[(x,y) for x,y in zip(ss,ss[1:]) if y<=r]
    adj={}
    for v in cells:
        x,y=v;a,b=sorted((T(x),T(y)))
        if x==y:
            adj[v]={(a,a)} if a<=r else set(); continue
        adj[v]={w for w in cells if
                (a<w[0]<b if w[0]==w[1] else a<=w[0]<w[1]<=b)}
    comps=tarjan(adj);periods=[]
    roots=[]
    for c in comps:
        v=next(iter(c))
        if len(c)==1 and v not in adj[v]:continue
        for u in c:
            if len(adj[u]&c)!=1:return None
        cyc=[v];u=next(iter(adj[v]&c))
        while u!=v:
            cyc.append(u);u=next(iter(adj[u]&c))
        assert len(cyc)==len(c)
        word=''.join('L' if y<=Q(1,6) else 'H' for x,y in cyc)
        z=fixed(word)
        for a,b in cyc:
            assert a<=z<=b
            roots.append(z);z=T(z)
        periods.append(len(cyc))
    return len(cells),sorted(periods),roots

def two_word_upper(A,B):
    # Both compositions have negative slope; A(B(.)) has positive slope.
    u=fixed(A+B);v=inverse(B,u)
    assert u<=v and inverse(A,v)==u
    for w in (A,B):
        assert u<=inverse(w,v)<=inverse(w,u)<=v
        for j in range(len(w)):
            assert max(inverse(w[j:],x) for x in (u,v))<=v
    return v

if __name__=='__main__':
    import sys
    w='H';prev=None
    for i in range(1,1+int(sys.argv[1]) if len(sys.argv)>1 else 7):
        r=fixed(w); out=certificate(r)
        assert out
        if prev:
            v=two_word_upper(prev,w)
            print(i,'period',len(w),'states',out[0], 'width',float(2*r),'upper',float(2*v),'gap',float(2*(v-r)))
            if len(w)==8:print('exact',2*r,2*v)
        prev=w; w=w+w[:-1]+('H' if w[-1]=='L' else 'L')
