"""Exhaustively check two finite instances of the independent-cell construction."""
from collections import Counter
from itertools import combinations


def triple_count(sites):
    points = set(sites)
    return sum(2*y-x in points for x, y in combinations(sorted(points), 2))


def four_free(sites):
    points = set(sites)
    return not any(2*y-x in points and 3*y-2*x in points
                   for x, y in combinations(sorted(points), 2))


def copies(base, scale):
    sums = Counter(x+z-2*y for x in base for y in base for z in base)
    shift = -max(sums, key=sums.get)
    return set(base) | {6*scale+x for x in base} | {12*scale+shift+x for x in base}


def ternary_labels(digits):
    labels = [0]
    for j in range(digits):
        labels += [z+3**j for z in labels]
    assert triple_count(labels) == 0
    return labels


def translated(cells, labels, stride):
    return {z*stride+x for c,z in zip(cells, labels, strict=True) for x in c}


def exact_count_cells():
    base = {0,1,3,4,9,10}
    q = copies(base, 11)
    assert triple_count(base) == 0 and four_free(q)
    rich = max(combinations(sorted(q), len(base)), key=triple_count)
    w = triple_count(rich)
    assert w >= 2
    h = 3
    labels = ternary_labels((h+w-2).bit_length())[:h+w-1]
    unit0, unit1 = {0,1,4}, {0,1,2}
    stride = 4*(max(q)+1)
    upper = translated([q]*h+[unit0|unit1]*(w-1),labels,stride)
    assert four_free(upper)
    attained = set()
    for i in range(h+1):
        for j in range(w):
            cells = [rich]*i+[base]*(h-i)+[unit1]*j+[unit0]*(w-1-j)
            a = translated(cells, labels, stride)
            assert len(a) == h*len(base)+3*(w-1)
            assert a <= upper and triple_count(a) == i*w+j
            attained.add(triple_count(a))
    assert attained == set(range((h+1)*w))
    print(f'{len(base)} points per large cell, weight {w}, all counts 0..{max(attained)}')


def occurrences(sites, pattern):
    return sum(all(z+x in sites for x in pattern) for z in sites)


def local_cells():
    # The three-point pattern produces two unit pairs and one distance-two pair.
    patterns = [{0,1,2},{0,1},{0,2},{0,3}]
    for first in range(2,4):
        for one in range(8,10):
            for two in range(5,7):
                for three in range(3,5):
                    targets = [first,one,two,three]
                    cells = []
                    for target, pattern in zip(targets,patterns,strict=True):
                        remainder = target-sum(occurrences(cell,pattern) for cell in cells)
                        assert remainder >= 0
                        cells.extend([pattern]*remainder)
                    # These 4-free high labels include many arithmetic triples.
                    labels = sorted(copies({0,1,3,4,9,10,12,13}, 14))[:len(cells)]
                    a = translated(cells, labels, 16)
                    assert four_free(a)
                    assert [occurrences(a,p) for p in patterns] == targets
    print('16 independently rounded systems of local triple and pair counts')


if __name__=='__main__':
    exact_count_cells()
    local_cells()
