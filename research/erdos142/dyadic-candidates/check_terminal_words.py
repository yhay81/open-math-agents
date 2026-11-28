"""Exact angular obstruction for the terminal five-term block.

Run with standard Python. All intervals inside each branch are open.
Independent of any numerical solver or generated certificate.
"""
from fractions import Fraction as Q
from itertools import product


# Columns of the two third differences on five consecutive samples.
COLUMNS = ((-1, 0), (3, -1), (-3, 3), (1, -3), (0, 1))
NORMALS = [(s*y, -s*x) for x, y in COLUMNS for s in (-1, 1)]


def support_line(word, normal, right):
    """Upper support of 4*Delta^3 at L, as an affine function in L.

    Branch 0 has physical interval (-L,L). Branch 1 has (-L,R), with
    R represented by its constant and linear coefficients in 'right'.
    """
    u, v = normal
    constant = linear = Q(0)
    for i, (x, y) in enumerate(COLUMNS):
        z = u*x+v*y
        if z > 0 and word[i] == 1:
            constant += 4*z*right[0]
            linear += 4*z*right[1]
        else:
            linear += 4*abs(z)
    return constant, linear


def possible(word, pair, lower, upper, right):
    # Intersection of strict linear inequalities in the single parameter L.
    # Allowed endpoints follow by continuity: if an endpoint with nonempty
    # angular intervals were feasible, so would a neighborhood on one side.
    for normal in NORMALS:
        constant, linear = support_line(word, normal, right)
        gap = normal[0]*pair[0]+normal[1]*pair[1]-constant
        if linear > 0:
            lower = max(lower,gap/linear)
        elif linear < 0:
            upper = min(upper,gap/linear)
        elif gap >= 0:
            return False
    return lower < upper


def verify():
    pieces = ((Q(0), Q(1,32), (Q(0),Q(1))),
              (Q(1,32), Q(1,10), (Q(1,12),-Q(5,3))))
    compared = [0,0]
    for word in product(range(2), repeat=5):
        carries = tuple(sum(w*col[j] for w,col in zip(word,COLUMNS)) for j in (0,1))
        # y=4(t-c) lies in (-.4,.4), so every third difference has |b|<3.2.
        for pair in product(range(-3,4),repeat=2):
            if pair==(0,0) or pair[1]<pair[0]:
                continue
            if any((b+c)%4 for b,c in zip(pair,carries)):
                continue
            for i,(a,b,r) in enumerate(pieces):
                compared[i] += 1
                assert not possible(word,pair,a,b,r),(word,pair,a,b)
    # Just above L=1/10 the new forbidden carry actually enters the interior.
    assert possible((0,0,0,1,1),(-1,2),Q(1,10),Q(101,1000),pieces[1][2])
    return compared


if __name__=='__main__':
    counts=verify()
    print(f'32 branch words; {sum(counts)} congruence-compatible interval tests passed.')
