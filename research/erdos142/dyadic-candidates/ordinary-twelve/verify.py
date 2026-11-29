"""Certify ordinary twelve-term rank at 128 directly from progression clauses."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

from check_rup import check
from encode import clauses, witnesses


def main():
    solver = os.environ.get('CADICAL') or shutil.which('cadical')
    if not solver:
        raise SystemExit('Set CADICAL to the path of a CaDiCaL executable with text LRAT support.')
    k = 12
    holes = {11,22,33,44,55,66,77,88,99,100,101,102,103,115,116}
    assert len(holes) == 15 and all(any(a+i*d in holes for i in range(k))
                                    for a,d in witnesses(128,k))
    print('113 selected sites verified against every ordinary progression.', flush=True)
    minimum = [0] * 129
    # Each prior cut is justified by a fresh LRAT refutation below.
    # The final target excludes fourteen holes; adding holes handles all smaller counts.
    cases = [(12,0),(23,1),(34,2),(45,3),(56,4),(67,5),
             (78,6),(89,7),(100,8),(111,9),(123,10),(128,14)]
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = (Path(tmp)/name for name in ('target.cnf','target.lrat'))
        for n, h in cases:
            variables, rows = clauses(n,k,h,minimum)
            with cnf.open('w') as f:
                print('p cnf',variables,len(rows),file=f)
                for row in rows:
                    print(*row,0,file=f)
            proc = subprocess.run([solver,'-q','--lrat=true','--binary=false',cnf,proof],
                                  stdout=subprocess.DEVNULL,check=False)
            assert proc.returncode == 20, (n,h,proc.returncode)
            last_id = check(cnf,proof)
            proof.unlink()
            print(f'{n} sites, {h} holes impossible, final LRAT ID {last_id}', flush=True)
            for width in range(n,129):
                minimum[width] = max(minimum[width],h+1)
    print('r_12(128) = 113')


if __name__ == '__main__':
    main()
