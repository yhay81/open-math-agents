"""Exhaustive checks for integer intervals and periodic odd-step masks."""

from collections.abc import Iterable


def as_mask(points: Iterable[int]) -> int:
    result = 0
    for point in points:
        result |= 1 << point
    return result


def interval_edges(length: int) -> set[int]:
    # Translating [1, length] to [0, length) preserves its differences.
    return {
        as_mask([start, start + gap, start + 2 * gap])
        for gap in range(1, (length - 1) // 2 + 1, 2)
        for start in range(length - 2 * gap)
    }


def periodic_edges(length: int) -> set[int]:
    # An odd half-period can produce just two distinct residues.
    return {
        as_mask((start + j * gap) % length for j in range(3))
        for start in range(length)
        for gap in range(1, length, 2)
    }


def maximum_sets(length: int, edges: set[int]) -> tuple[int, set[int]]:
    ending_at = [[] for _ in range(length)]
    for edge in edges:
        ending_at[edge.bit_length() - 1].append(edge)
    best_size = 0
    best_masks = set()

    def visit(i: int, mask: int, size: int) -> None:
        nonlocal best_size
        if size + length - i < best_size:
            return
        if i == length:
            if size > best_size:
                best_size = size
                best_masks.clear()
            best_masks.add(mask)
            return
        with_i = mask | (1 << i)
        if all(with_i & edge != edge for edge in ending_at[i]):
            visit(i + 1, with_i, size + 1)
        visit(i + 1, mask, size)

    visit(0, 0, 0)
    return best_size, best_masks


def interval_formula(length: int) -> int:
    if length < 2:
        return length
    quotient, residue = divmod(length, 4)
    return 2 * quotient + (1 if residue == 0 else 2)


def predicted_periodic_masks(length: int) -> set[int]:
    families = [(2, {0}), (4, {0, 1}), (8, {0, 1, 3, 4})]
    result = set()
    for period, template in families:
        if length % period:
            continue
        for shift in range(period):
            result.add(as_mask(i for i in range(length) if (i - shift) % period in template))
    return result


def main() -> None:
    for length in range(33):
        actual, _ = maximum_sets(length, interval_edges(length))
        expected = interval_formula(length)
        if actual != expected:
            raise AssertionError((length, actual, expected))
    print("Interval cardinalities verified for 0 <= N <= 32.")

    for length in range(2, 33, 2):
        actual, extremizers = maximum_sets(length, periodic_edges(length))
        expected = predicted_periodic_masks(length)
        if actual != length // 2 or extremizers != expected:
            raise AssertionError((length, actual, extremizers ^ expected))
    print("Cyclic cardinalities and every extremizing mask verified for even periods 2 through 32.")


if __name__ == "__main__":
    main()
