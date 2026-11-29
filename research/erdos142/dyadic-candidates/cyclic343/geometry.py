from collections import defaultdict
p,n=7,343
A={a+7*b+49*c for a in range(6) for b in range(6) for c in range(6)}
assert len(A)==216
S={x for x in range(49) if 557331324567136>>x&1}
assert len(S)==32 and {x%7 for x in S}==set(range(7))
assert all(not all((a+i*d)%49 in S for i in range(p)) for a in range(49) for d in range(1,49))
seen=defaultdict(set)
for a in range(n):
    for d in range(1,n):
        e=tuple(sorted((a+i*d)%n for i in range(p)))
        assert not A.issuperset(e)
        if d%p: seen[tuple(sorted(x%49 for x in e))].add(e)
assert len(seen)==1029
for a in range(49):
    for d in range(1,49):
        if d%7==0: continue
        raw=[a+i*d for i in range(p)]
        lifted={tuple(sorted((x+49*(s*(x%7)+t))%343 for x in raw)) for s in range(p) for t in range(p)}
        assert lifted==seen[tuple(sorted(x%49 for x in raw))]
print('Checked the 216- and 32-point witnesses and every transverse plane against the original cyclic progressions.')
