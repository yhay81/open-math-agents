"""Independent three-polygon sumset calculation at fixed rational erosions.

Use only the exact ordered field implementation from the sibling checker. Build
each sheet by half-planes, add polygon support functions, then integrate the
clipped union using the arrangement of its actual boundary segments.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement

from signed_sumset_exact import Q


def define_constants(unit, sqrt_two):
    global zero, one, root, b, R, G, V, U, half
    one, root = unit, sqrt_two
    zero = unit-unit
    h = root/3
    b = 1/(2*h)
    R = 2*(1+h)/7
    G = R/2
    V = (3-4*h)/7
    J = (10*h-4)/7
    U = (J+V)/2
    half = one/2


define_constants(Q(Fraction(1)), Q(Fraction(0), Fraction(1)))


def cross(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def hull(points):
    ordered = sorted(set(points))
    if len(ordered) < 3:
        return []

    def chain(sequence):
        result = []
        for point in sequence:
            while len(result) >= 2 and cross(result[-2], result[-1], point) <= zero:
                result.pop()
            result.append(point)
        return result[:-1]

    polygon = chain(ordered) + chain(reversed(ordered))
    return polygon if len(polygon) >= 3 else []


def intersection(planes):
    # Half-planes a*x+b*y <= c. All callers include a bounding box.
    points = []
    for (a,b,c), (d,e,f) in combinations(planes, 2):
        det = a*e-b*d
        if det == zero:
            continue
        x, y = (c*e-b*f)/det, (a*f-c*d)/det
        if all(i*x+j*y <= k for i,j,k in planes):
            points.append((x,y))
    return hull(points)


def sheet(start, end, shift, lower, upper, eps):
    constraints = [(-one,zero,-start), (one,zero,end)]
    for m,c in lower:
        constraints.append((m,-one, m*shift-c-eps))
    for m,c in upper:
        constraints.append((-m,one, c-m*shift-eps))
    return intersection(constraints)


def sheets(eps):
    # r(u)=r*u and l(u)=l0+l*u in the published polygon coordinates.
    r, l = b*(1-R), b*R
    l0 = half-l
    lower = sheet(zero, half-eps, zero,
                  [(-l,-l0),(r,-half)], [(r,zero)], eps)
    positive = sheet(half+eps,half+R,half, [(r,zero)],
                     [(-l,half-l0),(b-l,half-l0-b*U),
                      (b/2-l,half-l0-b*V/2)],eps)
    negative = sheet(half+eps,half+R,half,
                     [(r,-half),(r-b,-half+b*G)],
                     [(-l,-l0),(b/2-l,-l0-b*V/2)],eps)
    return lower, positive, negative


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def area(poly):
    return sum((x*v-y*u for (x,y),(u,v) in edges(poly)),zero)/2


def support_sums(first, second):
    planes = []
    for poly in (first, second):
        for (x,y),(u,v) in edges(poly):
            a, b = v-y, x-u
            support = sum((max(a*i+b*j for i,j in region)
                           for region in (first,second)),zero)
            planes.append((a,b,support))
    square = [(-one,zero,zero),(one,zero,one),(zero,-one,zero),(zero,one,one)]
    for dx in (zero,-one):
        for dy in (zero,one):
            shifted = [(a,b,c+a*dx+b*dy) for a,b,c in planes]
            clipped = intersection(square+shifted)
            if clipped:
                yield clipped


def empty_area(polygons):
    pieces = []
    all_edges = []
    xs = {zero,one}
    for poly in polygons:
        lines = []
        for (x,y),(u,v) in edges(poly):
            xs.add(x)
            if x == u:
                continue
            m = (v-y)/(u-x)
            lines.append((min(x,u),max(x,u),m,y-m*x))
        pieces.append(lines)
        all_edges.extend(lines)
    for (a,b,m,c), (s,t,n,e) in combinations(all_edges,2):
        left,right = max(a,s),min(b,t)
        if left < right and m != n:
            cut = (e-c)/(m-n)
            if left < cut < right:
                xs.add(cut)
    holes = zero
    cuts = sorted(xs)
    for lo,hi in zip(cuts,cuts[1:]):
        mid = (lo+hi)/2
        intervals = []
        for lines in pieces:
            ends = sorted(m*mid+c for a,b,m,c in lines if a < mid < b)
            if ends:
                assert len(ends)==2
                intervals.append(ends)
        frontier, missing = zero, zero
        for left,right in sorted(intervals):
            if frontier < left:
                missing += left-frontier
            frontier = max(frontier,right)
        holes += (hi-lo)*(missing+one-frontier)
    return holes


def check(eps):
    regions = sheets(eps)
    assert all(regions)
    occupied = sum((area(poly) for poly in regions),zero)
    pieces = [poly for p,q in combinations_with_replacement(regions,2)
              for poly in support_sums(p,q)]
    vacant = empty_area(pieces)
    E, L, H = (17-6*root)/28, 39*one/14+25*root/42, 16*one/7+16*root/21
    assert occupied == E-eps*L+eps*eps*(6+119*root/48)
    assert vacant == eps*H+eps*eps*(8+32*root/3)
    return [len(p) for p in regions], len(pieces)


if __name__=='__main__':
    for eps in (zero,one/3000000,one/2000000,one/1000000):
        sizes, count = check(eps)
        print(f'epsilon={eps.a}, sheet vertices={sizes}, clipped sum polygons={count}, '
              'both areas agree exactly', flush=True)
