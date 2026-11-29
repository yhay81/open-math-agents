"""Generate, solve and independently check all 31 residual profiles and a positive control."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import sys
import subprocess
from cube_cnf import make
from check_rup import check

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    solver,profiles=sys.argv[1:3]
    source=Path(profiles)
    models=source.read_text().splitlines()
    assert len(models)==31 and len(set(models))==31
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'case.cnf'
        proof=Path(tmp)/'case.lrat'
        counts=[4 if z%5 and z//5 else 0 for z in range(25)]
        make(counts,cnf)
        validated=subprocess.run([solver,'-q',cnf],capture_output=True,text=True)
        assert validated.returncode==10,validated.stdout
        sites=[int(x)-1 for line in validated.stdout.splitlines() if line.startswith('v ')
               for x in line[2:].split() if 1<=int(x)<=125]
        found=set(sites)
        assert len(found)==64 and all(any((a+i*d)%125 not in found for i in range(5))
                                      for a in range(125) for d in range(1,125))
        print('64-site normalized positive control passed',flush=True)
        for row,model in enumerate(models):
            mask,*code=map(int,model.split())
            counts=[code[z%5]//5**(z//5)%5 for z in range(25)]
            assert sum(counts)==65 and sum(1<<z for z,n in enumerate(counts) if n==4)==mask
            var,clauses=make(counts,cnf)
            answer=subprocess.run([solver,'-q','--lrat=true','--binary=false',cnf,proof],
                                  capture_output=True,text=True)
            assert answer.returncode==20,answer.stdout
            last=check(cnf,proof)
            print(row,var,clauses,last,digest(proof),'UNSAT verified',flush=True)
        print('All 31 independent empty-clause checks passed.')

if __name__=='__main__':
    main()
