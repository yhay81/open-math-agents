from itertools import combinations, product

expected = [
    "f7b80000000000000000000000001def 8420000000000000000000000004210",
    "ef780000000000000000000000001def 10840000000000000000000000004210",
]
sites = set(range(1, 129))
aps = [frozenset(a+i*d for i in range(5))
       for d in range(1,32) for a in range(1,129-4*d)]
window = set(range(1,14))
local = [e for e in aps if e <= window]
boundary = []
for k in range(11, 14):
    for row in combinations(sorted(window), k):
        w = set(row)
        if all(not e <= w for e in local):
            boundary.append(w)
types = {tuple(sorted(window-w)) for w in boundary}
assert types == {(4,9),(5,10)}
outputs = []
for l,r in product(sorted(types),repeat=2):
    if l>r: continue
    left=window-set(l); right={129-x for x in window-set(r)}
    yes=left|right
    no=(window|{129-x for x in window})-yes
    impossible=any(len(sites-set(range(a,a+115))-no)<11 for a in range(1,15))
    if impossible:
        assert l==r==(4,9)
        continue
    for e in aps:
        if len(e-yes)==1: no |= e-yes
    assert not (yes & no)
    # The upstream representatives put the (5,10) pattern on the left.
    if l==(4,9):
        yes={129-x for x in yes};no={129-x for x in no}
    b=lambda v: sum(1<<(x-1) for x in v)
    outputs.append((b(yes),b(no)))
observed=set(tuple(int(x,16) for x in row.split()) for row in expected)
assert observed==set(outputs)
for y,z in sorted(observed):
    print(f"{y:x} {z:x}")
print("two endpoint cases reconstructed from the sole large bound r5(115)<=67")
