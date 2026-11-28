"""Check local colored blocks and exact recurrence estimates without placing huge copies."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil


def triple_free(A):
    return all(2*b-a not in A for a in A for b in A if a < b)


def color_classes(h):
    colors = []
    for x in range(h):
        for C in colors:
            if all(2*b-x not in C for b in C):
                C.add(x)
                break
        else:
            colors.append({x})
    assert all(triple_free(C) for C in colors)
    return colors


def block_counts(h, center, counts, copies):
    colors = color_classes(h)
    previous = counts.copy()
    for I,J,K in product(colors, repeat=3):
        A = I | {center+y for y in J} | {2*center+z for z in K}
        for x in A:
            for y in A:
                d = y-x
                if d > 0 and y+d in A:
                    assert x in I and y-center in J and y+d-2*center in K and y+2*d not in A
                    counts[d] += copies
    for d in range(1,2*center+h):
        assert counts[d] - previous[d] == copies*max(0,h-2*abs(d-center))


def check_kernel(counts, slopes, widths, L):
    H = 1
    for w in widths:
        H *= ceil(4/w)
    lower = max(0, ceil(Fraction(L+1,2*H) - Fraction(1,2)))
    W = Fraction()
    for d in range(1,L+1):
        k = Fraction(1)
        for t,w in zip(slopes,widths):
            x = (d*t) % 1
            k *= max(0,1-2*min(x,1-x)/w)
        W += k*counts[d]
    assert W >= Fraction(lower*L,2*2**len(widths))


def main():
    counts = Counter()
    L = 128
    counts.update({d: L for d in range(1,16)})
    for h in (4,8,16,32):
        for j in range(9):
            block_counts(h,4*h+j*h//2,counts,L//h)
    assert min(counts[d] for d in range(1,L+1)) >= L//2
    for q in range(1,13):
        for a in range(q):
            check_kernel(counts,[Fraction(a,q)],[Fraction(1,2)],L)
            check_kernel(counts,[Fraction(a,q),Fraction(1,5)],[Fraction(1,4),Fraction(1,3)],L)
    # Replay a larger theoretical lower profile independently of the color classes.
    L = 1024
    guaranteed = {d: L//2 for d in range(1,L+1)}
    for a in range(7):
        check_kernel(guaranteed,[Fraction(a,7)],[Fraction(1,2)],L)
    print('Verified block counts at all differences 1..128 and 163 rational filter tests.')


if __name__ == '__main__':
    main()
