"""Find the shortest consecutive binary word forcing constancy at each degree."""
from itertools import product


def longest_word(degree):
    best = ()
    for initial in product((0, 1), repeat=degree + 1):
        if min(initial) == max(initial):
            continue
        differences = list(initial)
        edge = []
        while differences:
            edge.append(differences[-1])
            differences = [y - x for x, y in zip(differences, differences[1:])]
        word = list(initial)
        while True:
            for row in range(degree - 1, -1, -1):
                edge[row] += edge[row + 1]
            if edge[0] not in (0, 1):
                break
            word.append(edge[0])
            assert len(word) <= 2 * degree
        if len(word) > len(best):
            best = tuple(word)
    return best


if __name__ == "__main__":
    for degree in range(1, 15):
        witness = longest_word(degree)
        print(degree, len(witness) + 1, "".join(map(str, witness)))
