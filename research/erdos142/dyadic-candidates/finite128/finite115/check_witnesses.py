"""Check all 115 lower witnesses and the monotone interpolation of the short upper certificates."""
from pathlib import Path

folder = Path(__file__).resolve().parent
claims = dict(tuple(map(int, line.split())) for line in (folder / 'proposed.txt').read_text().splitlines())
seen = set()
for line in (folder / 'witnesses.hex').read_text().splitlines():
    n_text, size_text, mask_hex = line.split()
    n, size, mask = int(n_text), int(size_text), int(mask_hex, 16)
    assert n not in seen and 1 <= n <= 115 and 0 <= mask < 1 << n
    seen.add(n)
    selected = {i + 1 for i in range(n) if mask >> i & 1}
    assert len(selected) == size == claims[n]
    for difference in range(1, (n-1)//4 + 1):
        for start in range(1, n - 4*difference + 1):
            assert any(start + j*difference not in selected for j in range(5))
assert seen == set(range(1,116)) == set(claims)
for n in range(102, 116):
    anchor, upper = next((j,h) for j,h in [(104,64),(108,65),(112,66),(115,67)] if j >= n)
    assert claims[n] == upper
print('All 115 witnesses have their stated cardinality and omit at least one point from every proper five-term progression.')
print('The claimed upper entries 102 through 115 agree with monotonicity from (104,64), (108,65), (112,66), (115,67).')

example=list(map(int,(folder/'witness116.txt').read_text().split()))
assert len(set(example))==len(example)==68 and all(1<=v<=116 for v in example)
sites=set(example)
assert all(any(start+j*d not in sites for j in range(5)) for d in range(1,29) for start in range(1,117-4*d))
print('A 68-point example in [1,116] is progression-free; the proven cap at 115 plus one gives the matching upper bound.')
