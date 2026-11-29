"""Check the positive-hint (reverse unit propagation) subset of text LRAT."""
from pathlib import Path
import sys

def check(dimacs,proof):
    clauses={}
    with Path(dimacs).open() as f:
        for line in f:
            if line.startswith(('c','p')): continue
            lits=list(map(int,line.split()))
            assert lits and lits[-1]==0
            clauses[len(clauses)+1]=lits[:-1]
    last=len(clauses)
    found_empty=any(not c for c in clauses.values())
    with Path(proof).open() as f:
        for number,line in enumerate(f,1):
            tokens=line.split()
            if tokens[1]=='d':
                assert tokens[-1]=='0'
                for i in tokens[2:-1]:
                    clauses.pop(int(i),None)
                continue
            nums=list(map(int,tokens))
            sep=nums.index(0)
            cid=nums[0]
            assert cid>last and nums[-1]==0
            last=cid
            new=nums[1:sep]
            hints=nums[sep+1:-1]
            assert hints and min(hints)>0,('RAT or missing hint',number)
            assigned=set(-v for v in new)
            assert all(-v not in assigned for v in assigned)
            for idx,h in enumerate(hints):
                residual=[v for v in clauses[h] if -v not in assigned]
                assert len(residual)<=1,(number,h,residual)
                if not residual:
                    assert idx==len(hints)-1
                    break
                assert residual[0] not in assigned
                assigned.add(residual[0])
            else:
                raise AssertionError(('missing contradiction',number))
            clauses[cid]=new
            if not new: found_empty=True
    assert found_empty
    return last

if __name__=='__main__':
    print('Verified final empty clause, last ID',check(sys.argv[1],sys.argv[2]))
