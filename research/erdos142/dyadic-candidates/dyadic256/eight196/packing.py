"""Check a progression packing above each of the four 99-point halves."""
from pathlib import Path

WIDTH = 128
REPRESENTATIVES = (318344869274097583060233471983290924927,
                   338942672562976917386382997308844171199)
LOWER = 115169713879858871363378729750047566241899629623712836353119628646745475354607


def progressions(length):
    for step in range(1, (length - 1) // 7 + 1):
        for start in range(length - 7 * step):
            yield start, step, sum(1 << (start + i * step) for i in range(8))


def reflect(mask):
    return int(format(mask, '0128b')[::-1], 2)


def check_packing(left, chosen):
    used = set()
    fixed = {i for i in range(WIDTH) if left >> i & 1}
    for start, step in chosen:
        sites = {start + j * step for j in range(8)}
        assert len(sites) == 8 and min(sites) >= 0 and max(sites) < 2 * WIDTH
        assert {x for x in sites if x < WIDTH} <= fixed
        right = {x for x in sites if x >= WIDTH}
        assert right and used.isdisjoint(right)
        used.update(right)


def main():
    masks = list(REPRESENTATIVES) + [reflect(a) for a in REPRESENTATIVES]
    assert len(set(masks)) == 4
    rows = Path(__file__).with_name('packings.txt').read_text().splitlines()
    assert len(rows) == len(masks)
    for a, expected, row in zip(masks, (33, 36, 36, 33), rows):
        assert a.bit_count() == 99
        assert all(edge & a != edge for _, _, edge in progressions(WIDTH))
        chosen = [tuple(map(int, v.split(','))) for v in row.split()]
        check_packing(a, chosen)
        assert len(chosen) == expected >= 33
        print(a, len(chosen), 'disjoint right-side obstructions')
    assert 0 <= LOWER < (1 << 256) and LOWER.bit_count() == 192
    assert all(edge & LOWER != edge for _, _, edge in progressions(256))
    print('Verified the 192-point witness and the 196 upper bound given the 128-site classification.')


if __name__ == '__main__':
    main()
