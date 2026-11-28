"""Exact small-grid checks for arc retention, link paths, and separated blocks."""
from fractions import Fraction
from itertools import combinations
from math import lcm


def progressions(A, k):
    return [(a, b - a) for a, b in combinations(sorted(A), 2)
            if all(a + i * (b - a) in A for i in range(2, k))]


def modular_distance(x, n):
    return min(x % n, (-x) % n)


def check_arc(q, mask, width, slope):
    # Every endpoint lies on the grid. A half-grid shift integrates each open cell.
    scale = lcm(q, 2 * width.denominator, slope.denominator)
    step = int(scale * slope)
    centers = [scale * c // q for c in mask]
    arc_width = int(scale * width)
    accepted = [any(modular_distance(2*i+1-2*c, 2*scale) < arc_width for c in centers)
                for i in range(scale)]
    assert sum(accepted) == len(mask) * arc_width
    for d in range(1, 2 * slope.denominator + 1):
        hits = sum(all(accepted[(x + j*d*step) % scale] for j in range(3))
                   for x in range(scale))
        assert hits == len(mask) * max(0, arc_width - 2 * modular_distance(d*step, scale))


def check_links(A, triples):
    for x in A:
        graph = {y: set() for y in A if y != x}
        for a, d in triples:
            edge = {a, a+d, a+2*d}
            if x in edge:
                u, v = sorted(edge - {x})
                graph[u].add(v)
                graph[v].add(u)
        assert all(len(n) <= 2 for n in graph.values())
        unexplored = set(graph)
        while unexplored:
            todo = [next(iter(unexplored))]
            vertices = []
            while todo:
                y = todo.pop()
                if y in unexplored:
                    unexplored.remove(y)
                    vertices.append(y)
                    todo.extend(graph[y])
            assert sum(len(graph[y]) for y in vertices) == 2 * (len(vertices)-1)


def main():
    arc_cases = 0
    for q in (1, 3, 5, 7, 9):
        for bits in range(1, 1 << q):
            B = {x for x in range(q) if bits & (1 << x)}
            if any((x+d)%q in B and (x+2*d)%q in B for x in B for d in range(1,q)):
                continue
            for width in (Fraction(1,2*q), Fraction(1,3*q)):
                for slope in (Fraction(1,8), Fraction(3,11), Fraction(2,7)):
                    check_arc(q, B, width, slope)
                    arc_cases += 1
    links = blocks = 0
    for bits in range(1, 1 << 12):
        A = {i for i in range(12) if bits & 1 << i}
        if progressions(A, 4):
            continue
        triples = progressions(A, 3)
        check_links(A, triples)
        links += 1
        if max(A) >= 8 or triples:
            continue
        L = max(2, max(A)+1)
        counts = {}
        for x in A:
            for y in A:
                for z in A:
                    t = x + z - 2*y
                    counts[t] = counts.get(t, 0) + 1
        t = max(counts, key=counts.get)
        S = A | {10*L+x for x in A} | {20*L-t+x for x in A}
        trip = progressions(S,3)
        assert len(trip) == counts[t] and len(trip)*(4*L-3) >= len(A)**3
        assert not progressions(S,4) and all(9*L <= d <= 11*L for _,d in trip)
        blocks += 1
    print(f'{arc_cases} exact arc tests, {links} four-free link tests, {blocks} separated blocks')
    

if __name__ == '__main__':
    main()
