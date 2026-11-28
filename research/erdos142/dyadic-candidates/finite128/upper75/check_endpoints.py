"""Rebuild the two endpoint tables in Python and compare all propagated masks to C++."""
import argparse
import subprocess
from pathlib import Path

N = 128
T = 76
WIDTH = N - 115
ALL = (1 << N) - 1
END = (1 << WIDTH) - 1
SHORT = [
    0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14,
    15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23,
    24, 24, 25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33,
    33, 34,
]


def masks(length, span):
    for d in range(1, (span - 1) // (length - 1) + 1):
        shape = sum(1 << (d * j) for j in range(length))
        for i in range(span - d * (length - 1)):
            yield shape << i


def occupancy_bounds():
    supplied = dict(enumerate(SHORT))
    supplied.update({115: 67, 120: 70, 124: 73, 127: 75})
    bound = [0]
    for n in range(1, N):
        parts = (bound[j] + bound[n - j] for j in range(1, n))
        bound.append(min(supplied.get(n, n), min(parts, default=n)))
    return bound


def propagate(ones, holes, windows):
    while True:
        previous = ones | holes
        for window, inside_cap in windows:
            available_outside = ALL & ~holes & ~window
            selected_inside = (window & ones).bit_count()
            min_outside = T - inside_cap
            if selected_inside > inside_cap or available_outside.bit_count() < min_outside:
                return None
            if selected_inside == inside_cap:
                holes |= window & ~ones
            if available_outside.bit_count() == min_outside:
                ones |= available_outside
        if previous == ones | holes:
            return ones, holes


def check(program):
    bounds = occupancy_bounds()
    forbidden = list(masks(5, WIDTH))
    patterns = []
    for candidate in range(1 << WIDTH):
        if any((candidate & ap) == ap for ap in forbidden):
            continue
        if all((candidate & ((1 << j) - 1)).bit_count() >= T - bounds[N - j]
               for j in range(1, WIDTH + 1)):
            patterns.append(candidate)
    rows = []
    for v in [*range(5, len(SHORT)), *range(115, N)]:
        if v < 115 and any(bounds[i] + bounds[v-i] == bounds[v]
                           for i in range(1, v)):
            continue
        rows.extend((mask, bounds[v]) for mask in masks(v, N))
    surviving = {}
    for i, left in enumerate(patterns):
        for j in range(i, len(patterns)):
            right = sum(((patterns[j] >> b) & 1) << (N-1-b) for b in range(WIDTH))
            ones = left | right
            holes = (END | (END << (N - WIDTH))) ^ ones
            result = propagate(ones, holes, rows)
            if result is not None:
                surviving[(i,j)] = result
    raw = subprocess.check_output([str(program.resolve()), str(N), str(T), '--cases'], text=True)
    actual = {}
    for row in raw.splitlines():
        label, selected, excluded = row.split()
        key = tuple(map(int, label.split(':')))
        assert key not in actual
        actual[key] = int(selected,16), int(excluded,16)
    assert actual == surviving
    orientations = sum(1 if i == j else 2 for i,j in surviving)
    print(f'{len(patterns)} possible one-sided endpoint masks; '
          f'{len(surviving)} reflected pairs; {orientations} parity branches. '
          'All forced sites and forced holes agree.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('verifier', type=Path)
    check(parser.parse_args().verifier)
