"""Verify all affine support orbits by direct SAT, separately checking positive LRAT hints."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess
import sys
from profile_sat import Formula,Geometry
from check_rup import check

def main():
    d=Path(__file__).resolve().parent
    geometry=Geometry(d/'tables.tsv')
    rows=[list(map(int,s.split())) for s in (d/'orbits.tsv').read_text().splitlines()]
    assert len(rows)==1460 and len({row[0] for row in rows})==1460
    lo=int(sys.argv[2]) if len(sys.argv)>2 else 0
    high=int(sys.argv[3]) if len(sys.argv)>3 else len(rows)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'case.cnf'; proof=Path(tmp)/'case.lrat'
        heavy=sum(1<<z for z in range(25) if z%5 and z//5)
        Formula(geometry,heavy,heavy,[0,16,16,16,16],target=64).write(cnf)
        answer=subprocess.run([sys.argv[1],'-q',cnf],capture_output=True,text=True)
        assert answer.returncode==10,answer.stdout
        witness={int(x)-1 for line in answer.stdout.splitlines() if line.startswith('v ')
                 for x in line[2:].split() if 1<=int(x)<=125}
        assert len(witness)==64 and all(any((a+i*d)%125 not in witness for i in range(5))
                                        for a in range(125) for d in range(1,125))
        print('64-point control checked for every start and difference',file=sys.stderr)
        for i in range(lo,high):
            h,f,*cap=rows[i]
            inst=Formula(geometry,h,f,cap);inst.write(cnf)
            run=subprocess.run([sys.argv[1],'-q','--lrat=true','--binary=false',cnf,proof],
                               capture_output=True,text=True,timeout=300)
            if run.returncode!=20:raise RuntimeError((i,run.returncode,run.stdout))
            last=check(cnf,proof)
            print(i,h,len(inst.clauses),last,hashlib.sha256(proof.read_bytes()).hexdigest(),flush=True)

if __name__=='__main__':main()
