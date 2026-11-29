"""Replay all small-size primal and separating certificates with exact integers.

Compile regular_families_enum.cpp next to this file or pass its executable as argv[1].
The search used SciPy. This verifier uses only Python's standard library.
"""
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
enum=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/'regular_families_enum'
records=json.loads((HERE/'certificates.json').read_text())

def family(n,k,L):
    return [int(mask) for mask in subprocess.check_output([enum,str(n),str(k),str(L)]).splitlines()]

def profile(mask,n):
    return [((mask>>i)&1)+((mask>>(n-1-i))&1) for i in range((n+1)//2)]

def free(mask,n,k):
    for step in range(1,(n-1)//(k-1)+1):
        starts=mask
        for j in range(1,k):
            starts &= mask>>(j*step)
        if starts: return False
    return True

def main():
    assert {(row['n'],row['k']) for row in records}=={(n,k) for n in [2,4,8,16,32] for k in [3,4,5,6]}
    for row in records:
        n,k,rank,L=(row[key] for key in ['n','k','rank','regular'])
        assert rank<=n and 1<=L<=rank
        assert rank==n or not family(n,k,rank+1)
        assert [r['L'] for r in row['certificates']]==list(range(rank,L-1,-1))
        for rec in row['certificates']:
            ell=rec['L']
            if 'balanced' in rec:
                assert ell==L
                totals=[0]*((n+1)//2)
                for mask,weight in rec['balanced']:
                    assert 0<mask<2**n and mask.bit_count()==ell and free(mask,n,k) and weight>0
                    totals=[v+weight*a for v,a in zip(totals,profile(mask,n))]
                assert min(totals)>0 and len(set(totals))==1
            else:
                w=rec['separating']
                assert len(w)==(n+1)//2 and sum(w)<0
                all_masks=family(n,k,ell)
                assert all_masks and free(all_masks[0],n,k)
                for mask in all_masks:
                    assert sum(x*y for x,y in zip(w,profile(mask,n)))>=0
        print(f'n={n} k={k} ordinary={rank} uniform={L}')
    print('All 20 ordinary and regular values certified.')

if __name__=='__main__':
    main()
