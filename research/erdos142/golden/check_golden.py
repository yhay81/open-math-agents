"""Finite certificate for the mixed-radix sphere in Golden.md. Python 3."""
from collections import Counter
from fractions import Fraction
from math import prod


def fibonacci(n):
    f, g = 0, 1
    for _ in range(n):
        f, g = g, f + g
    return f


def energy(width, digit):
    y = digit - width // 2
    return y * (y + 1) // 2


def layer_size(widths, target):
    counts = [1] + [0] * target
    for width in widths:
        energies = Counter(energy(width, digit) for digit in range(width))
        counts = [
            sum(multiplicity * counts[s - e] for e, multiplicity in energies.items() if e <= s)
            for s in range(target + 1)
        ]
    return counts[target]


def check_case(j, capacity_index, widths, target, expected_count, expected_span):
    count = layer_size(widths, target)
    # Base larger than the total number of vectors packs all coefficients without carries.
    base = prod(widths) + 1
    packed = prod(sum(base ** energy(w, digit) for digit in range(w)) for w in widths)
    assert (packed // base**target) % base == count
    span = (prod(2 * w - 1 for w in widths) + 1) // 2
    q = fibonacci(capacity_index) // 4
    assert count == expected_count
    assert span == expected_span <= q
    assert 4 * q <= fibonacci(capacity_index)
    left, right = fibonacci(j), fibonacci(j + 1)
    scale = Fraction(right, left)
    assert right * right - left * right - left * left == -1
    steps = 0
    while (left, right) != (2, 3):
        assert 3 * left < 2 * right < 4 * left
        left, right = 2 * left - right, right - left
        steps += 1
    assert steps == (j - 3) // 2 and count > 2**steps
    print(f"j={j}, scale {scale}, {steps} halvings")
    print(f"span {span} <= {q}")
    print(f"layer {target} has {count} points > 2^{steps} = {2**steps}")
    return scale


def main():
    former = Fraction(fibonacci(172), fibonacci(171))
    left_endpoint = check_case(109, 109, [35] * 7 + [36] * 5, 609,
                               9_474_722_316_993_536, 6_717_464_548_117_695_269_870)
    right_endpoint = check_case(101, 102, [26] * 2 + [27] * 10, 351,
                                588_816_358_569_984, 227_441_155_210_349_720_225)
    assert right_endpoint < left_endpoint < former


if __name__ == "__main__":
    main()
