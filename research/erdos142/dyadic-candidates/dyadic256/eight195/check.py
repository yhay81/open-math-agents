"""Rebuild every positive 98-point family and test both orientations."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FAMILIES = {
    '51': (36, 15, 62),
    '50': (37997, 3585090, 32387),
    'a': (332, 2847, 268),
    'b': (3076119, 244508336, 3650080),
    'c': (693263, 199340093, 15755),
    'd': (19357, 3565467, 17353),
}
MAXIMA = (318344869274097583060233471983290924927,
          338942672562976917386382997308844171199)

def free(x, n):
    assert 0 <= x < 1 << n
    for d in range(1, (n-1)//7+1):
        starts = x
        for j in range(1, 8):
            starts &= x >> (j*d)
        if starts:
            return False
    return True

def tail():
    for x in MAXIMA:
        for w in (x, int(f'{x:0128b}'[::-1], 2)):
            assert free(w,128) and w.bit_count()==99
            assert max(99 + y.bit_count() for y in range(128)
                       if free(w | y<<128, 135)) <= 102
    for n, size, x in [
        (135,104,21692331044029256060700829928278498197375),
        (256,192,115169713879858871363378729750047566241899629623712836353119628646745475354607)]:
        assert x.bit_count()==size and free(x,n)
    print('99-point windows and both lower bounds verified', flush=True)

def replay(work):
    work.mkdir(parents=True,exist_ok=True)
    def run(*args):
        return subprocess.check_output(args,cwd=work,text=True)
    for name in ('ranks','cover64','reach49fast','reach49canon','cover128','test135'):
        subprocess.run([os.getenv('CXX','c++'),'-O3','-std=c++20',
                        str(HERE/(name+'.cpp')),'-o',str(work/name)],check=True)
    ranks=run('./ranks','51','50')
    (work/'ranks.log').write_text(ranks)
    for w,count in [(51,3704),(50,1083196)]:
        assert f'catalog {w} {count} nodes ' in ranks
        print(f'64-site catalogue {w}: {count}',flush=True)
    for name,(records,nodes,initial) in FAMILIES.items():
        file=name+'.bin'
        if name in ('51','50'):
            high=int(name)
            commands=['./cover64',str(98-high),'0','2000000',name,file]
        else:
            i='abcd'.index(name)
            commands=['./reach49fast' if i<2 else './reach49canon','8',
                      str(i*64),str((i+1)*64),file]
        out=run(*commands)
        (work/(name+'-generate.log')).write_text(out)
        assert (work/file).stat().st_size==16*records,(name,records)
        out=run('./test135',file)
        assert re.search(fr'excluded {2*records} oriented, {initial} meet initial seven',out),out
        out=run('./cover128','98','0',str(2*records),'1',file,'solution.txt')
        assert (work/'solution.txt').read_bytes()==b''
        assert f'finished {2*records} nodes {nodes} root ' in out,out[-200:]
        print(f'{name}: {2*records} orientations, {initial} initial sevens, {nodes} extension nodes',flush=True)
    print('Together with the empty-residue half exclusion: 192 <= r8(256) <= 195; r8(135) = 104.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--quick',action='store_true')
    parser.add_argument('--work',type=Path)
    args=parser.parse_args()
    tail()
    if not args.quick:
        if args.work: replay(args.work.resolve())
        else:
            with tempfile.TemporaryDirectory() as directory:
                replay(Path(directory))
