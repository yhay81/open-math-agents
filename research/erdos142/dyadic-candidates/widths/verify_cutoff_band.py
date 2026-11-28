"""Replay exact integer duals and the cutoff band for the continuous proof."""
from fractions import Fraction as F
from pathlib import Path
import argparse
from verify_six_width_duals import verify_one

def main(directory):
    threshold=F('0.30409709377719')
    radical=17-28*threshold
    assert radical>0 and radical**2>72
    bounds=[F(1,4)]+[verify_one(directory,256,i) for i in range(1,129)]
    for n in (512,1024):
        fine=[]
        for i in range(n//2+1):
            k,r=divmod(i,2)
            known=(bounds[k]+bounds[k+1])/2 if r else bounds[k]
            if (directory/f'lp-upper-{n}-{i}.json').is_file():
                known=min(known,verify_one(directory,n,i))
            fine.append(known)
        bounds=fine
    assert all(x!=threshold for x in bounds) and max(bounds)>threshold
    assert bounds[0]<threshold and bounds[-1]<threshold
    crossings=[(i+(threshold-l)/(r-l))/1024 for i,(l,r) in enumerate(zip(bounds,bounds[1:])) if (l-threshold)*(r-threshold)<0]
    assert len(crossings)==2
    assert F(4197,10000)<crossings[0]<crossings[1]<F(4212,10000)
    print('Area at least the algebraic construction requires cutoff in', *crossings)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    main(parser.parse_args().directory)
