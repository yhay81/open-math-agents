from pathlib import Path

examples = {
    40: 466395093552314701503064234174758747102,
    41: 252391606757273679290636767239154890684,
    42: 126195803378636839645318383619577445342,
    43: 463736637560742376350066263356754066334,
}
rows = [tuple(a + i*d for i in range(5)) for d in range(1,32) for a in range(1,129-4*d)]
assert len(rows) == 1984
for left_size, word in examples.items():
    sites = {i for i in range(1,129) if word & (1 << i)}
    assert sum(1 << i for i in sites) == word
    assert len(sites) == 73 and sum(i <= 64 for i in sites) == left_size
    assert all(any(i not in sites for i in progress) for progress in rows)
    print(f'ordinary 73-site witness with {left_size} sites in first half; all {len(rows)} progressions checked')

log = Path(__file__).with_name('shards.log')
if log.exists():
    cases = {}
    for ln in log.read_text().splitlines():
        label, idx, denom_label, denom, masks_label, masks, cutoff_label, cutoffs, nodes_label, nodes = ln.split()
        assert (label,denom_label,masks_label,cutoff_label,nodes_label) == ('part','denominator','masks','cutoff','nodes')
        idx,denom,masks,cutoffs,nodes = map(int,(idx,denom,masks,cutoffs,nodes))
        assert idx not in cases and denom==128 and cutoffs==0 and masks>0 and nodes>0
        cases[idx]=(masks,nodes)
    assert set(cases)==set(range(128))
    assert sum(v[0] for v in cases.values())==14_333_199
    print(f'{len(cases)} completed shards, {sum(v[0] for v in cases.values())} primary masks, {sum(v[1] for v in cases.values())} continuation nodes, zero cutoffs')
