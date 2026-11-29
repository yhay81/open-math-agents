"""Check the full cyclic exclusions and centered cube moments using integer counts."""
from fractions import Fraction
from pathlib import Path

here = Path(__file__).resolve().parent

def moments(n, k, mask):
    assert 0 < mask < 1 << n
    full = (1 << n) - 1
    def rotate(d):
        return ((mask >> d) | (mask << (n-d))) & full
    rotated = [rotate(d) for d in range(n)]
    for d in range(1, n):
        starts = mask
        for j in range(1, k):
            starts &= rotated[(j*d) % n]
        assert not starts
    a = mask.bit_count()
    overlap = [(mask & r).bit_count() for r in rotated]
    energy = sum(c*c for c in overlap)
    u2 = Fraction(n*energy, a**4)-1
    print(f'N={n} k={k} size={a} E={energy} U2/alpha={float(u2)**0.25:.6f}', end='')
    if k == 5:
        # For each pair of increments h,t, square the mean centered square-face
        # product. This sums out the last increment of the three-dimensional cube.
        total = 0
        for h in range(n):
            face = mask & rotated[h]
            for t in range(n):
                ht = (h+t) % n
                c4 = (face & rotated[t] & rotated[ht]).bit_count()
                c3 = ((face & rotated[t]).bit_count() +
                      (face & rotated[ht]).bit_count() +
                      (mask & rotated[t] & rotated[ht]).bit_count() +
                      (rotated[h] & rotated[t] & rotated[ht]).bit_count())
                c2 = 2*(overlap[h]+overlap[t])+overlap[ht]+overlap[(h-t) % n]
                face_sum = n**4*c4 - a*n**3*c3 + a*a*n*n*c2 - 3*n*a**4
                total += face_sum**2
        u3 = Fraction(total, n**4 * a**8)
        print(f' U3/alpha={float(u3)**0.125:.6f}', end='')
    print()

if __name__ == '__main__':
    for line in (here/'witnesses.hex').read_text().splitlines():
        n,k,value = line.split()
        moments(int(n),int(k),int(value,16))
