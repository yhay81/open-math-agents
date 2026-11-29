"""Find integer balancing certificates for circle boards formed from equal open cells."""
from collections import deque, defaultdict
from itertools import combinations
from fractions import Fraction
from math import lcm,gcd
from functools import reduce
from pathlib import Path
import sys,json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import eye,coo_matrix,hstack

def canon(board,q):
    return min(tuple(sorted((sgn*(x-o))%q for x in board)) for o in board for sgn in (-1,1))
def proof(q,board,r):
    n=q*r
    sites=[a*r+i for a in board for i in range(r)]
    ix={x:i for i,x in enumerate(sites)};nv=len(sites)
    words=[]
    for x in sites:
        for d in range(1,n//2+1):
            w=tuple(ix.get((x+j*d)%n,-1) for j in range(4))
            if min(w)>=0:words.append(w)
    ne=len(words)
    if ne==0:return
    rr=np.repeat(np.arange(ne),4);ii=np.array(words).flatten()
    E=coo_matrix((np.tile([1,-1,-1,1],ne),(rr,ii)),shape=(ne,nv)).tocsr()
    lp=linprog(np.r_[np.zeros(nv),-np.ones(ne)],A_ub=hstack([-E,eye(ne)]),b_ub=np.zeros(ne),bounds=[(None,None)]*nv+[(0,1)]*ne,method='highs')
    assert lp.success
    adj=[[] for z in sites]
    for j in np.nonzero(lp.x[nv:]<0.25)[0]:
        w=words[j]
        for a in w:
            for b in w:
                if a!=b:adj[a].append((b,int(j)))
    # Put strict derivative increase edges and equality edges in one graph.
    # A directed path from the larger point back to the smaller forces a contradiction.
    for i,x in enumerate(sites[:-1]):
        if sites[i+1]//r==x//r:
            adj[i].append((i+1,-1))
    shortest=None
    for i,x in enumerate(sites[:-1]):
        if sites[i+1]//r!=x//r:continue
        queue=deque([(i+1,())]);seen={i+1}
        while queue:
            a,path=queue.popleft()
            if a==i:
                if shortest is None or len(path)<len(shortest):shortest=path
                break
            for b,j in adj[a]:
                if b not in seen:
                    seen.add(b);queue.append((b,path+(j,)))
    if shortest is None:return
    chosen=set(shortest)-{-1}
    assert chosen
    opt=linprog(np.ones(ne),A_eq=E.T,b_eq=np.zeros(nv),bounds=[(int(i in chosen),None) for i in range(ne)],method='highs')
    assert opt.success
    entries=[(int(i),Fraction(float(opt.x[i])).limit_denominator(1000000)) for i in np.nonzero(opt.x>1e-7)[0]]
    scale=lcm(*(v.denominator for _,v in entries));weights=[int(scale*v) for _,v in entries]
    div=reduce(gcd,weights)
    ans=[];balance=[0]*nv
    for (index,_),k in zip(entries,weights):
        k//=div
        a,b,c,d=words[index]
        for z,sgn in zip((a,b,c,d),(1,-1,-1,1)):balance[z]+=sgn*k
        ans.append([sites[a],(sites[b]-sites[a])%n,k])
    assert not any(balance)
    return {'board':list(board),'r':r,'steps':ans}

def run(q):
    folder=Path(__file__).resolve().parent
    size=5*q//9+1
    reps=sorted({canon(b,q) for b in combinations(range(q),size)})
    path=folder/f'grid{q}.json'
    done=json.loads(path.read_text()) if path.exists() else []
    known={tuple(a['board']) for a in done}
    for idx,board in enumerate(reps):
        if board in known:continue
        for r in (2,3,4,5,6,7,8,9,12,14,18,20):
            entry=proof(q,board,r)
            if entry:
                done.append(entry);path.write_text(json.dumps(done))
                break
        else:print('survives',q,board,flush=True)
    print(q,size,len(reps),len(done),flush=True)
if __name__=='__main__':
    for q in map(int,sys.argv[1:]):run(q)
