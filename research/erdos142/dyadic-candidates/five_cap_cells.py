"""Exact coordinate check of pair bridges used in ternary-cube-even-lifts.md."""
from fractions import Fraction
from itertools import product

def step(left, right):
    return (right - left + 1) % 3 - 1

def main():
    # Distances are in eighteenth units. Cell interiors are (6a,6a+6).
    # A margin of 1/18 is attained at a sample in the most extreme cases.
    checked = 0
    for left, right in product(range(3), repeat=2):
        direction = step(left, right)
        centre = 6 * left + 3
        wall = centre + 3 * direction
        positions = [wall + (2 * i - 5) * direction for i in range(5)]
        assert all((point % 18) // 6 == (left if i < 3 else right)
                   for i, point in enumerate(positions))
        assert min(min(x % 6, 6 - x % 6) for x in positions) >= 1
        assert positions[0] - 2 * positions[2] + positions[4] == 0
        assert (6 * right - centre + 3 - 6 * direction) % 18 == 0
        checked += 1
    cap = {(x, y, (x*x + y*y) % 3) for x,y in product(range(3), repeat=2)}
    for a, b in product(cap, repeat=2):
        if a != b:
            assert tuple((-u-v) % 3 for u, v in zip(a, b)) not in cap
    print(f'{checked} ordered digit pairs validated at erosion below {Fraction(1,18)}')
    print(f'named cube template has {len(cap)} cap words and exceeds the rank-three limit {2**3}')

if __name__ == '__main__':
    main()
